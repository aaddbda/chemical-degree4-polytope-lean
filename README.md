# Polyhedral Characterization of Chemical Graphs of Maximum Degree Four and Phase Transitions of the Variable Euler–Sombor Index

Companion repository for the manuscript:

> **Wangchaohong Ke** (2026). *Polyhedral Characterization of Chemical Graphs of Maximum Degree Four and Phase Transitions of the Variable Euler–Sombor Index*.  
> School of Chemistry and Molecular Engineering, East China University of Science and Technology, Shanghai 200237, China (`kewangchaohong@gmail.com`, ORCID [`0009-0005-2875-719X`](https://orcid.org/0009-0005-2875-719X)).

## Key Results

- **Connected Realizability (Theorem 1):** Self-contained necessary and sufficient characterization of the 9-dimensional edge-degree count vectors $`v = (m_{12}, m_{13}, m_{14}, m_{22}, m_{23}, m_{24}, m_{33}, m_{34}, m_{44})`$ for connected simple chemical graphs ($`\Delta \le 4`$, $`n \ge 3`$, $`k \ge 0`$).
- **Exact Asymptotic Polytopes (Theorem 2):** Fixed-$`k`$ (or $`k = o(n)`$) limit $`P^0`$ is 7-dimensional with **14 facets** and **23 extreme points**; unrestricted-$`k`$ limit $`P^*`$ is 8-dimensional with **15 facets** and **28 extreme points**, verified independently by Normaliz and exact integer basis enumeration ($`\binom{14}{7} = 3432`$, $`\binom{15}{8} = 6435`$).
- **Divisibility & Periodicity (Theorems 3–4):** $`P_{n,1}/n = P^0 \iff 360360 \mid n`$; for every fixed $`k`$, extreme points of $`P_{n,k}`$ eventually form affine families modulo the minimal common modulus $`L = 360360`$.
- **Certified Persistent Facets (Theorem 5):** Lower bounds of **9, 14, and 72** persistent facets for $`k = 0, 1, 2`$ starting at $`n = 26, 21, 16`$, respectively, plus finite-reduction bound $`n < 987`$.
- **Resolution of P8 Open Questions (Theorems 6–7):**
  - *Global ($`n,k`$ fixed):* Both maximizing and minimizing edge-degree vectors of $`\mathrm{EU}_\lambda`$ are strictly unique and constant across $`-1 \le \lambda < 2`$ (no transitions in $`(-1, 0)`$; all 20 small-order exceptions for $`n \le 16`$ catalogued).
  - *Prescribed $`2`$-core $`H_p`$ ($`k = 4`$, $`n = p+6`$, $`p \ge 3`$):* Strict maximizer switch inside $`(-1, 0)`$ at exact rational $`\lambda_* = -16802/22513 \approx -0.746324`$.
- **Asymptotic Phase Diagram & 14-Index BID Benchmark:** Complete $`\mathrm{EU}_\lambda`$ diagram on $`P^0`$ (exact switch at $`\lambda_0 = (8\sqrt{22}-85)/28`$) and exact benchmarks across 14 classical BID indices.

## Verification Scope

- **Lean 4.36.0 (`lean/TrackFour.lean`):** **22/22** public declarations pass `lake build` and `python3 ../src/audit.py` with zero `sorry`, zero `native_decide`, and standard axioms only (`[propext, Classical.choice, Quot.sound]`).
- **Exact Computational Archive:** `1,425,782` reachable vectors (`k=0, n=4..35`; `k=1, n=4..30`; `k=2, n=4..25`; `(k,n)=(3,21)`), `11,924` extreme points with explicit graph witnesses, `22,000` relative facets, two independent C++17 enumerators, NetworkX atlas/tree cross-checks, Normaliz module-generator proofs, and outward-rounded integer enclosures.
- **Scope transparency:** Theorem 1 sufficiency, Normaliz module-generator runs, finite enumerations, and remaining Python interval checks are outside Lean.

## Reproduction

```bash
sha256sum -c SHA256SUMS.txt
cd lean && lake build && python3 ../src/audit.py
cd .. && bash verify.sh --quick   # or full `bash verify.sh` with PyNormaliz
```

To rebuild the manuscript PDF (`paper/Chemical_Polytope_VarEUS.pdf`), run `bash paper/build.sh` with `tectonic` installed.

## License

Apache-2.0 for code, data, and Lean formalizations; CC BY 4.0 for the companion manuscript.
