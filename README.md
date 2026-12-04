# Four-term arithmetic progressions over finite fields

Two research drafts prepared by Justin Bronder for specialist review. Bronder directed the investigation. AI models developed the arguments, wrote verification programs and reviewed the drafts. The manuscripts have received cross-model review and await human specialist review.

December 2026 · [Contact Justin Bronder](https://bronder.dev)

## Manuscripts

- [Asymptotic subrank of tensors supported on four linear forms](manuscripts/asymptotic-subrank-of-four-linear-forms.md) · [Download PDF](manuscripts/asymptotic-subrank-of-four-linear-forms.pdf?raw=true). The unit-coefficient tensor has full asymptotic subrank in matching characteristic for all sufficiently large primes, uniformly over four pairwise independent forms. For the four progression forms, exact certificates also cover every prime from 5 through 101. Section 4 applies the tight-hypergraph theorem and lifts its induced matching to the full tensor. Section 6 gives the finite certificate.
- [Four-colored arithmetic progression matchings over finite fields](manuscripts/four-colored-progression-matchings.md) · [Download PDF](manuscripts/four-colored-progression-matchings.pdf?raw=true). At five and seven, a fourth coordinate preserves the sharp three-color growth rate for matchings whose first three columns have only the designated triples. This gives lower bounds for unrestricted matchings and for the minimum partition rank over faithful weightings. Section 2 gives the collision and deletion argument, section 3 verifies its entropy condition, and section 5 gives a separate construction for every prime at least five.

## Reproducing the finite checks

From the repository root, run the commands below with Python 3. The subrank certificate requires SymPy (tested with 1.14.0). The four matching checks use the Python standard library.

~~~console
python -m pip install sympy
python scripts/check_prime_range.py
~~~

For a single subrank certificate append the desired prime, for example `python scripts/check_prime_range.py 5`. The default run prints one line per prime. The two rational comparisons reported as `short` and `long` certify each case.

~~~console
python scripts/check_four_ap_five_optimizer.py
python scripts/check_four_ap_seven_optimizer.py
python scripts/check_four_ap_product_laws.py
python scripts/check_four_ap_norm.py
~~~

The first two checks verify rational inequalities for the optimizers. The third checks four rational examples across primes 7, 11 and 13. The fourth enumerates small norm constructions. The limiting estimates and the passage from marginals to induced matchings are in the proofs.

## Rebuilding the PDFs

From the repository root, run `python scripts/build_pdfs.py` with Python 3.9 or later, Pandoc 3, and Tectonic. Both PDFs are built from the manuscript Markdown. Tectonic downloads its TeX bundle on first use.
