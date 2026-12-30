# Li's Criterion Positivity (`RiemannHypothesis.li_criterion_rhs`) via `RiemannHypothesis` & `SchoenfeldRH`

Lean 4 (`v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`) formalization of the positivity statement of Li's criterion:

$$\lambda_n := \sum_{\rho \in \text{nontrivialPosZeros}} 2 \operatorname{Re}\!\left(1 - \left(1 - \frac{1}{\rho}\right)^n\right) > 0 \qquad (\forall n > 0),$$

matching the exact verbatim definitions `RiemannHypothesis.nontrivialPosZeros`, `RiemannHypothesis.lambda`, and theorem target `RiemannHypothesis.li_criterion_rhs` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Paper/RiemannHypothesisEquivalents.lean).

## Architecture & Upstream Verification

1. **Pure-Mathlib core (`LiCriterionPositivity/LiCriterion.lean`, `Audit.lean`)**:
   - Depends **only on Mathlib**, introduces **zero custom `axiom`s**, and contains zero `sorry`, `admit`, or `native_decide`.
   - Proves `RiemannHypothesis.li_criterion_rhs_of_rh` from `_root_.RiemannHypothesis` and the two classical analytic zero-set facts `NontrivialPosZerosData` (`Summable (fun ρ ↦ 1 / ‖ρ‖^2)` and `nontrivialPosZeros.Infinite`).
2. **Full `SchoenfeldRH` discharge (`VerifyWithSchoenfeldRH.lean`)**:
   - Verified directly against Andrew V. Sutherland's `SchoenfeldRH` (`https://math.mit.edu/~drew/shortgrh/`, Lean `v4.35.0`, Mathlib `56a00585`).
   - Proves `nontrivialPosZerosData_of_RH (hRH : _root_.RiemannHypothesis) : NontrivialPosZerosData` (via `SchoenfeldRH.summable_zero_inv_norm_sq`, `SchoenfeldRH.hasSum_poisson`, `SchoenfeldRH.logDeriv_riemannZeta_eq`, `SchoenfeldRH.P4.bounds`, and Mathlib's `riemannZeta_conj`), yielding **`VerifyWithSchoenfeldRH.li_criterion_rhs_of_riemannHypothesis`** from Mathlib's `RiemannHypothesis` alone.
   - Combined with the MIT-audited unconditional proof of Mathlib's `RiemannHypothesis` in `grh-lean` (`grh-compact/src/Main.lean :: riemannHypothesis`, Comparator v4.35.0 PASS at `https://math.mit.edu/~drew/shortgrh/`), this completely closes `RiemannHypothesis.li_criterion_rhs`.

## Proof Outline

- Under `RiemannHypothesis`, every $\rho \in \text{nontrivialPosZeros}$ satisfies $\operatorname{Re}\rho = 1/2$, so $|1 - 1/\rho| = |(\rho - 1)/\rho| = 1$, whence $2\operatorname{Re}(1 - (1 - 1/\rho)^n) \ge 0$ for every $\rho$.
- An elementary induction gives $|(1 - z)^n - (1 - nz)| \le C_n |z|^2$ for $|z| \le 2$; applying this to $z = 1/\rho$ (where $|1/\rho| \le 2$ and $\operatorname{Re}(1/\rho) = \frac{1}{2|\rho|^2}$) bounds each term by $(n + 2C_n)/|\rho|^2$, establishing absolute summability from `Summable (1 / ‖ρ‖^2)`.
- For $n > 0$, the polynomial $P(X) = (X - 1)^n - X^n$ satisfies $P(0) = (-1)^n \ne 0$, so $P$ has only finitely many roots. Since `nontrivialPosZeros` is infinite, there exists $\rho_0 \in \text{nontrivialPosZeros}$ with $w := (1 - 1/\rho_0)^n \ne 1$. Because $|w| = 1$ and $w \ne 1$, we have $\operatorname{Re} w < 1$, yielding $0 < 2(1 - \operatorname{Re} w) \le \lambda_n$.
- In `VerifyWithSchoenfeldRH.lean`, `nontrivialPosZeros.Infinite` is proved by contradicting `SchoenfeldRH.hasSum_poisson` at large real $\beta$ against the $\frac{1}{2}\log((\beta+1/2)/2 - 1) \to \infty$ growth of `digamma`, plus conjugation symmetry `riemannZeta_conj`.

## Verification

Run `./replay.sh` (or `lake build LiCriterionPositivity Audit && lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Audit.lean`). All theorems pass `#guard_msgs in #print axioms` with strictly `[propext, Classical.choice, Quot.sound]`.
