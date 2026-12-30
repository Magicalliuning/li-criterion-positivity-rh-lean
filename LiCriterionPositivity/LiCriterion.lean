module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Normed.Field.Basic

@[expose] public section

open Complex

namespace RiemannHypothesis

/-- The nontrivial zeros of the Riemann zeta function with positive imaginary part.
Verbatim copy of `RiemannHypothesis.nontrivialPosZeros` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`). -/
def nontrivialPosZeros : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ riemannZeta z = 0}

/-- Li's numbers `λ_n = ∑_ρ (1 - (1 - 1/ρ)^n)` written over conjugate pairs with positive
imaginary part. Verbatim copy of `RiemannHypothesis.lambda` from
`google-deepmind/formal-conjectures` (`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`). -/
noncomputable def lambda (n : ℕ) : ℝ :=
  ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re

/-- The two classical analytic properties of the critical-strip zero set of `ζ` under RH:
square-summability of `1 / ‖ρ‖` and infinitude of nontrivial zeros with positive imaginary part.
Both are discharged unconditionally from `_root_.RiemannHypothesis` via `SchoenfeldRH` in
`VerifyWithSchoenfeldRH.lean`. -/
def NontrivialPosZerosData : Prop :=
  Summable (fun ρ : nontrivialPosZeros ↦ (1 : ℝ) / ‖(ρ : ℂ)‖ ^ 2) ∧
    nontrivialPosZeros.Infinite

private lemma re_eq_half_of_mem_nontrivialPosZeros (hRH : _root_.RiemannHypothesis)
    {ρ : ℂ} (hρ : ρ ∈ nontrivialPosZeros) : ρ.re = 1 / 2 := by
  obtain ⟨h0, h1, _, hζ⟩ := hρ
  apply hRH ρ hζ
  · rintro ⟨m, rfl⟩
    have hm : (-2 * ((m : ℂ) + 1)).re = -2 * ((m : ℝ) + 1) := by simp
    rw [hm] at h0
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · intro h
    rw [h] at h1
    norm_num at h1

private lemma norm_one_sub_inv_eq_one {ρ : ℂ} (hre : ρ.re = 1 / 2) :
    ‖1 - 1 / ρ‖ = 1 := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    rw [h] at hre
    norm_num at hre
  have hsub : 1 - 1 / ρ = (ρ - 1) / ρ := by
    field_simp [hρ0]
  have hnsq : Complex.normSq (ρ - 1) = Complex.normSq ρ := by
    simp [Complex.normSq_apply, hre]
    ring
  have hnorm : ‖ρ - 1‖ = ‖ρ‖ := by
    rw [Complex.norm_def, Complex.norm_def, hnsq]
  rw [hsub, norm_div, hnorm, div_self (norm_ne_zero_iff.mpr hρ0)]

private lemma li_term_nonneg (hRH : _root_.RiemannHypothesis) (n : ℕ)
    (ρ : nontrivialPosZeros) :
    0 ≤ 2 * (1 - (1 - 1 / ρ.1) ^ n).re := by
  have hre := re_eq_half_of_mem_nontrivialPosZeros hRH ρ.2
  have h1 : ‖(1 - 1 / ρ.1) ^ n‖ = 1 := by
    rw [norm_pow, norm_one_sub_inv_eq_one hre, one_pow]
  have hle : ((1 - 1 / ρ.1) ^ n).re ≤ 1 := by
    calc
      ((1 - 1 / ρ.1) ^ n).re ≤ ‖(1 - 1 / ρ.1) ^ n‖ := Complex.re_le_norm _
      _ = 1 := h1
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma pow_one_sub_taylor_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ 2 →
      ‖(1 - z) ^ n - (1 - (n : ℂ) * z)‖ ≤ C * ‖z‖ ^ 2 := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, fun z _ ↦ ?_⟩
    simp
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    refine ⟨3 * C + (n : ℝ), by positivity, fun z hz ↦ ?_⟩
    have hid : (1 - z) ^ (n + 1) - (1 - ((n + 1 : ℕ) : ℂ) * z) =
        (1 - z) * ((1 - z) ^ n - (1 - (n : ℂ) * z)) + (n : ℂ) * z ^ 2 := by
      push_cast
      ring
    have h1z : ‖1 - z‖ ≤ 3 := by
      calc
        ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
        _ = 1 + ‖z‖ := by simp
        _ ≤ 3 := by linarith
    calc
      ‖(1 - z) ^ (n + 1) - (1 - ((n + 1 : ℕ) : ℂ) * z)‖
          = ‖(1 - z) * ((1 - z) ^ n - (1 - (n : ℂ) * z)) + (n : ℂ) * z ^ 2‖ := by rw [hid]
      _ ≤ ‖(1 - z) * ((1 - z) ^ n - (1 - (n : ℂ) * z))‖ + ‖(n : ℂ) * z ^ 2‖ :=
        norm_add_le _ _
      _ = ‖1 - z‖ * ‖(1 - z) ^ n - (1 - (n : ℂ) * z)‖ + (n : ℝ) * ‖z‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      _ ≤ 3 * (C * ‖z‖ ^ 2) + (n : ℝ) * ‖z‖ ^ 2 := by
        have hstep := hC z hz
        have hmul : ‖1 - z‖ * ‖(1 - z) ^ n - (1 - (n : ℂ) * z)‖ ≤ 3 * (C * ‖z‖ ^ 2) :=
          mul_le_mul h1z hstep (norm_nonneg _) (by positivity)
        linarith
      _ = (3 * C + (n : ℝ)) * ‖z‖ ^ 2 := by ring

private lemma summable_li_terms (hRH : _root_.RiemannHypothesis)
    (hSum : Summable (fun ρ : nontrivialPosZeros ↦ (1 : ℝ) / ‖(ρ : ℂ)‖ ^ 2)) (n : ℕ) :
    Summable (fun ρ : nontrivialPosZeros ↦ 2 * (1 - (1 - 1 / ρ.1) ^ n).re) := by
  obtain ⟨C, hC0, hC⟩ := pow_one_sub_taylor_bound n
  refine Summable.of_nonneg_of_le (li_term_nonneg hRH n) (fun ρ ↦ ?_)
    (hSum.mul_left ((n : ℝ) + 2 * C))
  have hre := re_eq_half_of_mem_nontrivialPosZeros hRH ρ.2
  have hnorm_ge : (1 : ℝ) / 2 ≤ ‖ρ.1‖ := by
    calc
      (1 : ℝ) / 2 = ρ.1.re := hre.symm
      _ ≤ ‖ρ.1‖ := Complex.re_le_norm ρ.1
  have hnorm_pos : 0 < ‖ρ.1‖ := lt_of_lt_of_le (by norm_num) hnorm_ge
  have hz_le : ‖1 / ρ.1‖ ≤ 2 := by
    rw [one_div, norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; exact hnorm_ge)
  have hrem := hC (1 / ρ.1) hz_le
  have hdecomp : 1 - (1 - 1 / ρ.1) ^ n =
      (n : ℂ) * (1 / ρ.1) - ((1 - 1 / ρ.1) ^ n - (1 - (n : ℂ) * (1 / ρ.1))) := by ring
  have hlin_re : ((n : ℂ) * (1 / ρ.1)).re = (n : ℝ) / 2 * (1 / ‖ρ.1‖ ^ 2) := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, one_div, Complex.inv_re, hre,
      ← Complex.sq_norm]
    ring
  have hrem_re : -((1 - 1 / ρ.1) ^ n - (1 - (n : ℂ) * (1 / ρ.1))).re ≤ C * (1 / ‖ρ.1‖ ^ 2) := by
    have h1 : -((1 - 1 / ρ.1) ^ n - (1 - (n : ℂ) * (1 / ρ.1))).re ≤
        ‖(1 - 1 / ρ.1) ^ n - (1 - (n : ℂ) * (1 / ρ.1))‖ := by
      have ha := neg_le_abs ((1 - 1 / ρ.1) ^ n - (1 - (n : ℂ) * (1 / ρ.1))).re
      have hb := Complex.abs_re_le_norm ((1 - 1 / ρ.1) ^ n - (1 - (n : ℂ) * (1 / ρ.1)))
      linarith
    have h2 : ‖1 / ρ.1‖ ^ 2 = 1 / ‖ρ.1‖ ^ 2 := by
      rw [one_div, norm_inv, inv_pow, one_div]
    rw [h2] at hrem
    linarith
  have hre_total : (1 - (1 - 1 / ρ.1) ^ n).re ≤ ((n : ℝ) / 2 + C) * (1 / ‖ρ.1‖ ^ 2) := by
    rw [hdecomp, Complex.sub_re, hlin_re]
    linarith
  linarith

private lemma exists_zero_pow_ne_one (hInf : nontrivialPosZeros.Infinite)
    {n : ℕ} (hn : 0 < n) :
    ∃ ρ : nontrivialPosZeros, (1 - 1 / ρ.1) ^ n ≠ 1 := by
  let P : Polynomial ℂ := (Polynomial.X - 1) ^ n - Polynomial.X ^ n
  have hP_ne : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_zero, zero_sub, zero_pow hn.ne', sub_zero] at hev
    exact pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0) hev
  have hfin : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hnot_sub : ¬ nontrivialPosZeros ⊆ (P.roots.toFinset : Set ℂ) := fun hsub ↦
    hInf (hfin.subset hsub)
  obtain ⟨z, hz_mem, hz_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨⟨z, hz_mem⟩, ?_⟩
  intro hpow
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz_mem
    simp [nontrivialPosZeros] at hz_mem
  have heval : P.eval z = 0 := by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have h1 : 1 - 1 / z = (z - 1) / z := by field_simp [hz0]
    rw [h1, div_pow] at hpow
    have hzn : z ^ n ≠ 0 := pow_ne_zero n hz0
    have hmul : (z - 1) ^ n = z ^ n := (div_eq_one_iff_eq hzn).mp hpow
    exact sub_eq_zero.mpr hmul
  have hroot : z ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr heval
  exact hz_not (Multiset.mem_toFinset.mpr hroot)

/-- **Li's Criterion (Positivity Direction)**: Under `RiemannHypothesis` and the classical
analytic zero-set properties (`NontrivialPosZerosData`, discharged from `RiemannHypothesis` via
`SchoenfeldRH` in `VerifyWithSchoenfeldRH.lean`), every Li coefficient `λ_n` (`n > 0`) is strictly
positive. -/
theorem li_criterion_rhs_of_rh (hRH : _root_.RiemannHypothesis) (hData : NontrivialPosZerosData)
    {n : ℕ} (hn : 0 < n) :
    0 < lambda n := by
  obtain ⟨hSum, hInf⟩ := hData
  have hSumm := summable_li_terms hRH hSum n
  obtain ⟨ρ₀, hρ₀⟩ := exists_zero_pow_ne_one hInf hn
  have hre₀ := re_eq_half_of_mem_nontrivialPosZeros hRH ρ₀.2
  set w : ℂ := (1 - 1 / ρ₀.1) ^ n with hw_def
  have hw_norm : ‖w‖ = 1 := by
    rw [hw_def, norm_pow, norm_one_sub_inv_eq_one hre₀, one_pow]
  have hw_re_lt : w.re < 1 := by
    by_contra hge
    push Not at hge
    have hnsq : w.re ^ 2 + w.im ^ 2 = 1 := by
      have h1 : Complex.normSq w = ‖w‖ ^ 2 := (Complex.sq_norm w).symm
      rw [hw_norm, one_pow, Complex.normSq_apply] at h1
      nlinarith
    have hre_eq : w.re = 1 := by nlinarith
    have him_eq : w.im = 0 := by nlinarith
    apply hρ₀
    exact Complex.ext (by simp [hre_eq]) (by simp [him_eq])
  have hterm_pos : 0 < 2 * (1 - (1 - 1 / ρ₀.1) ^ n).re := by
    rw [← hw_def, Complex.sub_re, Complex.one_re]
    linarith
  have hle : 2 * (1 - (1 - 1 / ρ₀.1) ^ n).re ≤ lambda n :=
    hSumm.le_tsum ρ₀ fun ρ _ ↦ li_term_nonneg hRH n ρ
  exact lt_of_lt_of_le hterm_pos hle

end RiemannHypothesis
end
