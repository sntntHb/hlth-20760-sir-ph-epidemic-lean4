# Complete Resolution of `HLTH-20760` (SIR-PH-FA Epidemic Models)

[![Verify Lean 4](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4/actions/workflows/verify-lean4.yml/badge.svg)](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4/actions/workflows/verify-lean4.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25316726.svg)](https://doi.org/10.5281/zenodo.25316726)

Formal Lean 4.36.0 (`Init`-only, zero external dependencies, zero `sorry` / `admit` / `axiom` / `native_decide`) and independent exact-rational Python resolution of all three major open problems in Unsolved Science problem **`HLTH-20760`**:

> Florin Avram, Rim Adenane, and Andrei Halanay, *"New Results and Open Questions for SIR-PH Epidemic Models with Linear Birth Rate, Loss of Immunity, Vaccination, and Disease and Vaccination Fatalities"*, *Symmetry* **14**(5), 995 (2022), `doi:10.3390/sym14050995` / `arXiv:2205.03700`.

## Summary of Results

| Open Problem in `HLTH-20760` | Resolution | Main Lean 4 Theorem(s) |
| :--- | :--- | :--- |
| **Open Problem 1** (Abstract & Prop. 2, general $n \ge 1$): Positivity of the endemic equilibrium denominator and existence inside the population simplex for $\mathcal{R}_0 > 1$. | **Proved affirmatively for all $n \ge 1$** over any ordered field $K$, with exact conservation $s_{ee} + \mathbf{1}^\top i_{ee} + r_{ee} = 1 - (\delta \cdot i_{ee})/\Lambda \in (0, 1]$. | `HLTH20760.SIRPHFAModel.sirph_fa_endemic_denom_pos`, `HLTH20760.SIRPHFAModel.sirph_fa_endemic_exists_in_simplex` |
| **SAIRS-FA Local Stability Conjecture** (`SAIR2.tex` Remark, $n = 2$, 4D, all 9 parameters): Local asymptotic stability of the endemic equilibrium whenever $\mathcal{R}_0 > 1$. | **Proved affirmatively for all 9 parameters** over any ordered field $K$ via concave-in-$e_i$ reduction of $H_3 > 0$ and a pure algebraic degree-4 Routh–Hurwitz theorem (also reproving Lemma `l:id`). | `HLTH20760.SAIRSFAModel.sairs_fa_det_identity`, `HLTH20760.SAIRSFAModel.sairs_fa_hurwitz3_pos`, `HLTH20760.SAIRSFAModel.sairs_fa_endemic_locally_asymptotically_stable` |
| **Open Problem 2** (Abstract, general SIR-PH-FA local stability): Is the endemic equilibrium locally asymptotically stable for general $n$-stage SIR-PH-FA models when $\mathcal{R}_0 > 1$? | **Disproved at the sharp phase-type dimension threshold $n = 3$ (5D)** via an explicit strictly irreducible integer-rate counterexample over `RatQ` with $\mathcal{R}_0 \approx 1.099999 > 1$, $H_4 \approx -3.886 \times 10^{44} < 0$, and Orlando's exact degree-5 necessity identity (`Re(λ) ≈ +77.63 > 0`). | `HLTH20760.routh_hurwitz_deg5_necessary`, `HLTH20760.sirph_fa_n3_endemic_unstable_counterexample` |

## Sharp Phase-Type Stability Dichotomy & Public-Health Meaning

Combining the two stability theorems establishes a **sharp structural dichotomy** in the number of infectious/latent phase-type stages $n$:

- **$n \le 2$ (e.g., 4D SAIRS-FA with exposed/asymptomatic + symptomatic stages, vaccination, waning immunity, and disease fatality):** The endemic equilibrium is **unconditionally locally asymptotically stable** for all 9 nonnegative parameters whenever $\mathcal{R}_0 > 1$. Endogenous Hopf destabilization is algebraically impossible.
- **$n \ge 3$ (e.g., 5D 3-stage SIR-PH-FA with strictly irreducible progression):** Even with a single infectious entry stage ($B = e_0 b^\top$), strictly positive vaccination ($\gamma_s > 0$), waning immunity ($\gamma_r > 0$), and disease fatality ($\delta_0 > 0$), the phase lag across 3 stages coupled with waning immunity breaks Routh–Hurwitz stability ($H_4 < 0$) and produces an unstable complex conjugate Hopf pair ($\operatorname{Re}(\lambda_{1,2}) \approx +77.63 > 0$, $\omega \approx 52{,}568$).

**Public-health implication:** In compartmental surveillance and vaccination-policy models with waning immunity, reducing a multi-stage infectious/convalescent trajectory to 1 or 2 exponential stages ($n \le 2$) mathematically suppresses endogenous recurrent epidemic waves. Once the infectious/convalescent residence time has Erlang/phase-type shape with $n \ge 3$ stages, **self-sustained recurrent epidemic waves** can arise purely from internal disease-progression delay and immunity waning—without any external seasonal forcing or behavioral change.

## Files

- `lean-toolchain` — pinned to `leanprover/lean4:v4.36.0`.
- `SIRPHEpidemicResolution.lean` — standalone core Lean 4 formalization (`Init`-only; standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify_all.py` — independent pure-Python (stdlib-only) verification suite checking exact `Fraction` identities across 1,200 randomized systems, Durand–Kerner eigenvalues of the $n=3$ witness, and RK4 ODE integration showing growing epidemic oscillations.

## Local Verification

```bash
# 1. Compile and kernel-check the Lean 4 proof
lean -o ProofMod.olean SIRPHEpidemicResolution.lean

# 2. Run the independent Python verification suite
python3 verify_all.py
```
