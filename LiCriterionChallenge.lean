module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Palomar Challenge: Li's Criterion Positivity (`RiemannHypothesis.li_criterion_rhs`) under RH
-/

@[expose] public section

namespace RiemannHypothesis

def nontrivialPosZeros : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ riemannZeta z = 0}

noncomputable def lambda (n : ℕ) : ℝ :=
  ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re

def NontrivialPosZerosData : Prop :=
  Summable (fun ρ : nontrivialPosZeros ↦ (1 : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ∧
    nontrivialPosZeros.Infinite

theorem li_criterion_rhs_of_rh (hRH : _root_.RiemannHypothesis) (hData : NontrivialPosZerosData)
    {n : ℕ} (hn : 0 < n) :
    0 < lambda n := by
  sorry

theorem li_criterion_rhs_of_riemannHypothesis (hRH : _root_.RiemannHypothesis)
    {n : ℕ} (hn : 0 < n) :
    0 < lambda n := by
  sorry

end RiemannHypothesis

end
