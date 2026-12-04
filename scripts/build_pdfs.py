"""Build both reader PDFs with Python 3.9+, Pandoc 3 and Tectonic.

From the repository root: python scripts/build_pdfs.py
Place pandoc and tectonic on PATH. Tectonic downloads its TeX bundle on first use.
The PDF timestamp defaults to the date printed in the draft. SOURCE_DATE_EPOCH
can override it. Temporary TeX files use the system temporary directory.
"""

import json
import os
import re
import shutil
import stat
import subprocess
import tempfile
from datetime import datetime, timezone
from pathlib import Path


ROOT = Path(__file__).absolute().parents[1]
SCRIPTS = "https://github.com/Aargau/four-ap-tensors/blob/main/scripts/"
TEMPLATE = r"""\documentclass[11pt,letterpaper]{article}
\usepackage[hmargin=0.95in,top=0.9in,bottom=0.88in]{geometry}
\usepackage{amsmath,amssymb,unicode-math}
\usepackage{array,booktabs,calc,longtable}
\usepackage{xcolor}
\usepackage{bookmark}
\definecolor{linkblue}{HTML}{174B71}
\hypersetup{colorlinks,allcolors=linkblue,pdftitle={$title-meta$},pdfauthor={$author-meta$}}
\urlstyle{same}
\providecommand{\lt}{<}
\providecommand{\tightlist}{\raggedright\setlength{\itemsep}{0.25em}\setlength{\parskip}{0pt}}
\setcounter{secnumdepth}{-1}
\setlength{\emergencystretch}{2em}
\clubpenalty=8000
\widowpenalty=8000
\raggedbottom
\begin{document}
\let\setminus\smallsetminus
\begin{center}
\parbox{0.9\linewidth}{\centering\LARGE\bfseries $title$}\par
\vspace{0.75em}
{\large $byline$\par}
\vspace{0.25em}
{\small $release$\par}
\end{center}
\begin{abstract}
$abstract$
\end{abstract}
{\small\noindent\textit{$disclosure$}\par}
$body$
\end{document}
"""


def prepare(source, filename):
    source = re.sub(r"\$`(.*?)`\$", r"$\1$", source)
    source = re.sub(r"^```math\n(.*?)^```$", r"$$\n\1$$", source, flags=re.M | re.S)
    source = source.replace("](../scripts/", "](" + SCRIPTS)

    # Pandoc derives print widths from the dashes in a pipe table's divider.
    # Give the long integer-potential column room and allow breaks after commas.
    divider = "|---|" + "-" * 40 + "|" + "-" * 22 + ":|" + "-" * 25 + ":|"
    source = source.replace("|---|---|---:|---:|", divider)
    source = re.sub(r"(?<=\| )\d+(?:,\d+){6,}(?= \|)",
                    lambda group: group[0].replace(",", ", "), source)

    front, rest = source.split("\n## Abstract\n", 1)
    title, byline, release, disclosure, download = front.strip().split("\n\n")
    if download.replace("?raw=true)", ")") != f"[Download the typeset PDF]({filename})":
        raise ValueError(f"Unexpected PDF link in {filename}")
    abstract, body = rest.strip().split("\n## ", 1)
    author = re.fullmatch(r"\*\*(.+?)\*\*.*", byline).group(1)
    metadata = dict(title=title.removeprefix("# "), byline=byline, author=author,
                    release=release, abstract=abstract.strip(), disclosure=disclosure)
    yaml = "\n".join(f"{key}: {json.dumps(val, ensure_ascii=False)}" for key, val in metadata.items())
    date = datetime.strptime(release.split(" · ")[1], "%B %d, %Y")
    epoch = int(date.replace(tzinfo=timezone.utc).timestamp())
    return f"---\n{yaml}\n---\n\n## {body}\n", str(epoch)


def check_path(path):
    """Reject linked ancestors and existing hardlinked files before publication."""
    for item in (*reversed(path.parents), path):
        try:
            info = item.lstat()
        except FileNotFoundError:
            if item == path:
                return
            raise
        reparse = getattr(info, "st_file_attributes", 0) & stat.FILE_ATTRIBUTE_REPARSE_POINT
        if stat.S_ISLNK(info.st_mode) or reparse:
            raise ValueError(f"Linked or reparse path: {item}")
        if stat.S_ISREG(info.st_mode) and info.st_nlink != 1:
            raise ValueError(f"Hardlinked file: {item}")


def render(source, workspace, template):
    tex = workspace / source.with_suffix(".tex").name
    markdown, epoch = prepare(source.read_text(encoding="utf-8"), source.with_suffix(".pdf").name)
    subprocess.run(
        ["pandoc", "--from=markdown", "--to=latex", "--no-highlight", "--standalone",
         "--shift-heading-level-by=-1", "--template", str(template), "--output", str(tex)],
        input=markdown.encode("utf-8"), check=True,
    )
    environment = os.environ.copy()
    environment.setdefault("SOURCE_DATE_EPOCH", epoch)
    subprocess.run(["tectonic", "--keep-logs", tex.name], env=environment, cwd=workspace, check=True)
    log = tex.with_suffix(".log").read_text(encoding="utf-8")
    defect = re.search(r"^.*(?:Overfull \\[hv]box|Missing character:).*$", log, re.M)
    if defect:
        raise ValueError(f"{source.name}: {defect[0]}")


def build():
    manuscripts = ROOT / "manuscripts"
    sources = [
        manuscripts / "asymptotic-subrank-of-four-linear-forms.md",
        manuscripts / "four-colored-progression-matchings.md",
    ]
    outputs = [source.with_suffix(".pdf") for source in sources]
    for path in [Path(__file__).absolute(), *sources, *outputs, Path(tempfile.gettempdir())]:
        check_path(path)

    with tempfile.TemporaryDirectory() as directory:
        workspace = Path(directory)
        template = workspace / "article.tex"
        template.write_text(TEMPLATE, encoding="utf-8")
        for source in sources:
            render(source, workspace, template)
        # Stage both finished PDFs on the destination filesystem before either replacement.
        with tempfile.TemporaryDirectory(dir=manuscripts) as staged:
            for output in outputs:
                shutil.copyfile(workspace / output.name, Path(staged) / output.name)
            for output in outputs:
                check_path(output)
                (Path(staged) / output.name).replace(output)
                print(output.relative_to(ROOT))


if __name__ == "__main__":
    build()
