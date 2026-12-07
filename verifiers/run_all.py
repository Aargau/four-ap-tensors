"""Master runner for all standard-library verifiers in four-ap-workspace."""
from pathlib import Path
import runpy
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (without -O).")
    print("=== [1/3] Running C01 & C02 Verifier (verify_claims_1_2.py) ===", flush=True)
    runpy.run_path(str(HERE / "verify_claims_1_2.py"), run_name="__main__")
    print("\n=== [2/3] Running C03 All-Primes Verifier (fourth_completion/verify_all.py) ===",
          flush=True)
    runpy.run_path(str(HERE / "fourth_completion" / "verify_all.py"), run_name="__main__")
    print("\n=== [3/3] Running C04a analytic and finite certificates ===", flush=True)
    subrank = HERE / "subrank"
    for checker in ("negative_control_3ap.py", "tail.py", "moderate.py", "mixture.py",
                    "ap_swap_excess.py"):
        subprocess.run([sys.executable, str(subrank / checker)], check=True)
    subprocess.run([sys.executable, str(subrank / "finite.py"), "5", "2003", "--jobs", "4"],
                   check=True)
    print("\nALL WORKSPACE VERIFIERS PASSED.", flush=True)


if __name__ == "__main__":
    sys.exit(main())
