# Four-term arithmetic progressions over finite fields

Research manuscripts, pure-stdlib exact verifiers, and Lean 4 formalizations by **Justin Bronder** on four-term arithmetic progression (4-AP) matchings, four-linear-form tensor subrank, and single-copy entropy inequalities over finite fields.

December 6, 2026 · [Contact Justin Bronder](https://bronder.dev) · License: Apache-2.0

---

## Manuscripts

- **[Four-colored arithmetic progression matchings over finite fields](manuscripts/four-colored-progression-matchings.md)** · **[Download PDF](manuscripts/four-colored-progression-matchings.pdf?raw=true)** *(supplement: [fourth-completion-all-primes.md](manuscripts/fourth-completion-all-primes.md))*. Proves that the four-colored 4-AP matching growth rate satisfies $L_{p,4} \ge \Gamma_{p,3}$ for **every prime $p \ge 5$** (exact within both the clean-first-three and clean-last-three projection subclasses), gives an independent finitary quadratic-norm transfer with $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$, and deduces faithful partition-rank base $\ge \Gamma_{p,3}$ over every coefficient field.
- **[Asymptotic subrank of tensors supported on four linear forms](manuscripts/asymptotic-subrank-of-four-linear-forms.md)** · **[Download PDF](manuscripts/asymptotic-subrank-of-four-linear-forms.pdf?raw=true)** *(supplements: [progression-swap-entropy.md](manuscripts/progression-swap-entropy.md), [uniform-subrank-cutoff.md](manuscripts/uniform-subrank-cutoff.md))*. Proves $\widetilde{Q}_K(T_{4\text{-AP}}) = p$ (and indicator partition rank $p^{m-o(m)}$) in characteristic $p$ for **every prime $p \ge 5$**, and $\widetilde{Q}_K(T_L) = p$ for four arbitrary pairwise independent linear forms at every prime $p \ge 42{,}500$. At $p = 5$, $\widetilde{Q}_K(T_{4\text{-AP}}) = 5$ (including a full proof of AVZ Theorem 3 for all $k \ge 2$) is unconditionally formalized in Lean 4.

---

## Status per Headline Theorem

> **Scope boundary:** Only the $p = 5$ unit 4-AP asymptotic subrank theorem (`FourAP.four_ap_asymp_subrank_five`, together with general `AVZTheorem3General`) and the standalone single-copy claims (`C01`, `C02`, `C04b`) are formalized in Lean 4. The all-primes matching manuscript and the $p \ge 7$ / $p \ge 42{,}500$ ranges of the subrank manuscript are backed by exact rational / outward-rounded interval Python verifiers and cross-model review (*not* in Lean).

| Headline Theorem | Artifact | Verification Status |
| :--- | :--- | :--- |
| **$\widetilde{Q}_K(T_{4\text{-AP}}) = 5$ over any field $K$ of characteristic $5$** | [`lean/FourAP/SubrankFive/`](lean/FourAP/SubrankFive/) (`FourAP.four_ap_asymp_subrank_five`) | `lean-compiled` (unconditional; `AVZTheorem3General` & `AVZTheorem3PhiFive` formalized in Lean 4, `0 sorry`, `0 native_decide`, standard axioms; blind-audited by Astra 6.2 & Claude Mythos 5.2; indicator partition rank $5^{m-o(m)}$ follows on paper via Cor. 1, not in Lean) |
| **$\widetilde{Q}_K(T_{4\text{-AP}}) = p$ and indicator partition rank $p^{m-o(m)}$ ($\mathrm{char}\,K = p$) for every prime $p \ge 7$** | [`manuscripts/asymptotic-subrank-of-four-linear-forms.md`](manuscripts/asymptotic-subrank-of-four-linear-forms.md) + [`verifiers/subrank/`](verifiers/subrank/) | `model-audited` proof; `verifier-audited` finite ($5 \le p \le 2003$) & swap-entropy ($p \ge 2000$) certificates (*not in Lean*) |
| **$\widetilde{Q}_K(T_L) = p$ for arbitrary 4 pairwise independent forms on $\mathbb{F}_p^2$ at every prime $p \ge 42{,}500$** | [`manuscripts/uniform-subrank-cutoff.md`](manuscripts/uniform-subrank-cutoff.md) + [`verifiers/subrank/`](verifiers/subrank/) | `model-audited` proof; `verifier-audited` collision & 6-digit Gibbs bounds (*not in Lean*) |
| **4-colored 4-AP matching growth rate $L_{p,4} \ge \Gamma_{p,3}$ for every prime $p \ge 5$** (exact in clean-first-three & clean-last-three subclasses; faithful partition-rank base $\ge \Gamma_{p,3}$ over every field) | [`manuscripts/four-colored-progression-matchings.md`](manuscripts/four-colored-progression-matchings.md) + [`verifiers/fourth_completion/`](verifiers/fourth_completion/) | `model-audited` proof; `verifier-audited` entropy slack $\Delta_p > 0.023\text{ bits}$ (*not in Lean*) |
| **Finitary quadratic-norm transfer $M_{p,4}(2h) \ge \frac{(q-1)^2(q+1)}{6q^2} s$ and $\Gamma_{p,3} > \sqrt{p\Gamma_{p,4}}$ ($p \ge 5$)** | [`manuscripts/four-colored-progression-matchings.md`](manuscripts/four-colored-progression-matchings.md) (Thm 3) + [`verifiers/fourth_completion/verify_all.py`](verifiers/fourth_completion/verify_all.py) | `model-audited` transfer proof; `verifier-audited` rate comparison (*not in Lean*) |
| **Single-copy rank surcharge (`C01`), prime sum–difference dichotomy (`C02`), and uniform $< 2$ slope-`−3` / $H(A+3B) \le \frac{25}{13}M$ bounds (`C04b`)** | [`lean/FourAP/`](lean/FourAP/) + [`claims/`](claims/) | `lean-compiled` for all statements listed in [`lean/README.md`](lean/README.md) (`0 sorry`, standard axioms) |
| **Unrestricted 4-colored 4-AP matching optimum $L_{p,4} \in [\Gamma_{p,3}, p]$ and dimension dependence of $\sigma(11, n)$** | [`manuscripts/four-colored-progression-matchings.md`](manuscripts/four-colored-progression-matchings.md), [`claims/C04-open-problems.md`](claims/C04-open-problems.md) | `open` |

---

## Reproducing All Checks

### 1. Pure-stdlib Python 3.9+ verifiers (no third-party packages; run without `-O`)

```console
python verifiers/fourth_completion/verify_all.py
python verifiers/verify_claims_1_2.py
python verifiers/subrank/negative_control_3ap.py
python verifiers/subrank/tail.py
python verifiers/subrank/moderate.py
python verifiers/subrank/mixture.py
python verifiers/subrank/ap_swap_excess.py
python verifiers/subrank/finite.py 5 2003 --jobs 4
```

Or run the entire suite at once via `python verifiers/run_all.py`. The original December 4 SymPy / small-prime scripts (`check_prime_range.py`, `check_four_ap_*.py`) are also preserved in [`scripts/`](scripts/).

### 2. Lean 4 kernel checks (`v4.36.0`, Mathlib `fc4f59e5`, 45 `#guard_msgs` axiom guards)

```console
lake -d lean exe cache get
lake -d lean build
lake -d lean env lean lean/Verify.lean
```

---

## AI Contributions & Human Review Status

Justin Bronder directed the investigation, established the formal/exact-certificate verification standards and epistemic boundaries, reviewed the manuscripts, and takes sole responsibility for all claims. **OpenAI Astra 6.2 (`gpt-6.2-astra`)**, **Anthropic Claude Mythos 5.2**, and **Google Gemini Carbon** developed proofs, standalone Python verifiers, Lean 4 formalizations, and independent blind adversarial audits (detailed in each manuscript's AI Contributions section). External human specialist peer review is pending.
