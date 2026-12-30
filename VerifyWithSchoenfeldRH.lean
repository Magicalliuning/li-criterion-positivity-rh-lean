import LiCriterionPositivity
import SchoenfeldRH.ZeroSum.Basic
import SchoenfeldRH.ZeroSum.RealAxis
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open Complex

namespace VerifyWithSchoenfeldRH

private lemma riemannXi_eq_zero_of_mem_nontrivialPosZeros {ρ : ℂ}
    (hρ : ρ ∈ RiemannHypothesis.nontrivialPosZeros) : riemannXi ρ = 0 := by
  obtain ⟨h0, h1, _, hζ⟩ := hρ
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
  rw [riemannXi_eq_mul_completedRiemannZeta hρ0 hρ1]
  rw [riemannZeta_def_of_ne_zero hρ0] at hζ
  have hΓ : Complex.Gammaℝ ρ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h0
  have hΛ : completedRiemannZeta ρ = 0 := (div_eq_zero_iff.mp hζ).resolve_right hΓ
  simp [hΛ]

private lemma riemannZeta_eq_zero_of_riemannXi_eq_zero {ρ : ℂ}
    (h : riemannXi ρ = 0) : riemannZeta ρ = 0 := by
  obtain ⟨h0, h1⟩ := SchoenfeldRH.riemannXi_zero_re_mem h
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have hρ1 : ρ ≠ 1 := by rintro rfl; simp at h1
  rw [riemannXi_eq_mul_completedRiemannZeta hρ0 hρ1] at h
  have hΛ : completedRiemannZeta ρ = 0 := by
    have h' : ρ * (ρ - 1) * completedRiemannZeta ρ = 0 :=
      (div_eq_zero_iff.mp h).resolve_right two_ne_zero
    rcases mul_eq_zero.mp h' with h' | h'
    · rcases mul_eq_zero.mp h' with h' | h'
      · exact absurd h' hρ0
      · exact absurd (sub_eq_zero.mp h') hρ1
    · exact h'
  rw [riemannZeta_def_of_ne_zero hρ0, hΛ, zero_div]

private lemma one_le_analyticOrderNatAt_riemannXi {ρ : ℂ}
    (h : riemannXi ρ = 0) :
    1 ≤ analyticOrderNatAt riemannXi ρ := by
  have hana : AnalyticAt ℂ riemannXi ρ :=
    differentiable_riemannXi.analyticAt ρ
  have hne_zero : analyticOrderAt riemannXi ρ ≠ 0 := by
    rw [hana.analyticOrderAt_ne_zero]
    exact h
  have hne_top : analyticOrderAt riemannXi ρ ≠ ⊤ := by
    intro htop
    have hanaU : AnalyticOnNhd ℂ riemannXi Set.univ :=
      analyticOnNhd_univ_iff_differentiable.mpr differentiable_riemannXi
    have hfun : Set.EqOn riemannXi 0 Set.univ :=
      hanaU.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop)
    have h0 : riemannXi 0 = 0 := hfun (Set.mem_univ 0)
    rw [riemannXi_zero] at h0
    norm_num at h0
  have hpos : 0 < analyticOrderNatAt riemannXi ρ := by
    rw [analyticOrderNatAt]
    cases hord : analyticOrderAt riemannXi ρ with
    | top => exact absurd hord hne_top
    | coe m =>
      have hm : m ≠ 0 := by
        intro hm0
        rw [hm0] at hord
        exact hne_zero hord
      simpa using Nat.pos_of_ne_zero hm
  exact hpos

private lemma summable_inv_norm_sq_of_RH (hRH : _root_.RiemannHypothesis) :
    Summable (fun ρ : RiemannHypothesis.nontrivialPosZeros ↦ (1 : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
  let ι : RiemannHypothesis.nontrivialPosZeros → {z : ℂ // riemannXi z = 0} :=
    fun ρ ↦ ⟨ρ.1, riemannXi_eq_zero_of_mem_nontrivialPosZeros ρ.2⟩
  have hι : Function.Injective ι := fun a b hab ↦
    Subtype.ext (congrArg (Subtype.val : {z : ℂ // riemannXi z = 0} → ℂ) hab)
  have hs := (SchoenfeldRH.summable_zero_inv_norm_sq hRH).comp_injective hι
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun ρ ↦ ?_) hs
  have h1 : (1 : ℝ) ≤ (analyticOrderNatAt riemannXi ρ.1 : ℝ) := by
    exact_mod_cast one_le_analyticOrderNatAt_riemannXi (riemannXi_eq_zero_of_mem_nontrivialPosZeros ρ.2)
  exact div_le_div_of_nonneg_right h1 (by positivity)

private lemma re_LSeries_vonMangoldt_le_at_two {x : ℝ} (hx : 2 ≤ x) :
    (LSeries (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (x : ℂ)).re ≤
      (LSeries (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (2 : ℂ)).re := by
  have hsx : LSeriesSummable (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (x : ℂ) := by
    apply ArithmeticFunction.LSeriesSummable_vonMangoldt
    simp only [Complex.ofReal_re]
    linarith
  have hs2 : LSeriesSummable (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (2 : ℂ) := by
    apply ArithmeticFunction.LSeriesSummable_vonMangoldt
    norm_num
  have hsum_x : Summable (fun n ↦ (LSeries.term (fun k ↦ ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (x : ℂ) n).re) :=
    (Complex.hasSum_re hsx.hasSum).summable
  have hsum_2 : Summable (fun n ↦ (LSeries.term (fun k ↦ ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ)) (2 : ℂ) n).re) :=
    (Complex.hasSum_re hs2.hasSum).summable
  rw [LSeries, LSeries, (Complex.hasSum_re hsx.hasSum).tsum_eq.symm,
    (Complex.hasSum_re hs2.hasSum).tsum_eq.symm]
  refine hsum_x.tsum_le_tsum (fun n ↦ ?_) hsum_2
  cases n with
  | zero => simp [LSeries.term]
  | succ k =>
    have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    simp only [LSeries.term, Nat.succ_ne_zero, ↓reduceIte]
    have hpow_x : (((k + 1 : ℕ) : ℂ)) ^ (x : ℂ) = ((((k + 1 : ℕ) : ℝ) ^ x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
    have hpow_2 : (((k + 1 : ℕ) : ℂ)) ^ (2 : ℂ) = ((((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.ofReal_cpow hn_pos.le]
    rw [hpow_x, hpow_2, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.ofReal_re,
      Complex.ofReal_re]
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_pos_of_pos hn_pos 2)
      (Real.rpow_le_rpow_of_exponent_le hn_ge1 hx)

private lemma infinite_riemannXi_zeros_of_RH (hRH : _root_.RiemannHypothesis) :
    {ρ : ℂ | riemannXi ρ = 0}.Infinite := by
  intro hfin
  have : Finite {ρ : ℂ // riemannXi ρ = 0} := hfin.to_subtype
  let _ : Fintype {ρ : ℂ // riemannXi ρ = 0} := Fintype.ofFinite _
  set M : ℝ := ∑ ρ : {ρ : ℂ // riemannXi ρ = 0},
    (analyticOrderNatAt riemannXi ρ.1 : ℝ)
  set C2 : ℝ := (LSeries (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (2 : ℂ)).re
  set β : ℝ := max 5 (4 * Real.exp (2 * (M + C2 + Real.log Real.pi / 2 + 1)) + 4)
  have hβ5 : 5 ≤ β := le_max_left _ _
  have hβ_pos : 0 < β := by linarith
  -- Upper bound from `hasSum_poisson` on the finite zero set.
  have hpois := SchoenfeldRH.hasSum_poisson hRH hβ_pos
  have hupper : (deriv riemannXi ((β + 1 / 2 : ℝ) : ℂ) /
      riemannXi ((β + 1 / 2 : ℝ) : ℂ)).re ≤ M := by
    rw [← hpois.tsum_eq, tsum_fintype]
    refine Finset.sum_le_sum fun ρ _ ↦ ?_
    have hfrac : β / (β ^ 2 + ρ.1.im ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg ρ.1.im]
    calc
      (analyticOrderNatAt riemannXi ρ.1 : ℝ) * (β / (β ^ 2 + ρ.1.im ^ 2))
          ≤ (analyticOrderNatAt riemannXi ρ.1 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
      _ = (analyticOrderNatAt riemannXi ρ.1 : ℝ) := mul_one _
  -- Lower bound from `logDeriv_riemannZeta_eq` + `P4.bounds.1`.
  set s : ℂ := ((β + 1 / 2 : ℝ) : ℂ) with hs_def
  have hs : 1 < s.re := by rw [hs_def, Complex.ofReal_re]; linarith
  have key := SchoenfeldRH.logDeriv_riemannZeta_eq hs
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  set L := LSeries (fun n ↦ ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s with hL_def
  have hxpos : 0 < (β + 1 / 2) / 2 := by linarith
  have hhalf : s / 2 = (((β + 1 / 2) / 2 : ℝ) : ℂ) := by rw [hs_def]; push_cast; ring
  set d : ℝ := deriv Real.Gamma ((β + 1 / 2) / 2) / Real.Gamma ((β + 1 / 2) / 2)
  have hψ : Complex.digamma (s / 2) = (d : ℂ) := by
    rw [hhalf]; exact SchoenfeldRH.P4.digamma_ofReal_eq hxpos
  have hξ : deriv riemannXi s / riemannXi s = -L +
      ((1 / (β + 1 / 2) + 1 / (β - 1 / 2) - 1 / 2 * Real.log Real.pi + 1 / 2 * d : ℝ) : ℂ) := by
    have e : deriv riemannXi s / riemannXi s =
        -L + 1 / s + 1 / (s - 1) +
        (-(1 / 2) * (Real.log Real.pi : ℂ) + 1 / 2 * Complex.digamma (s / 2)) := by
      linear_combination (-1 : ℂ) * key + hL
    rw [e, hψ, hs_def]
    push_cast
    ring_nf
  have hL_le : L.re ≤ C2 := re_LSeries_vonMangoldt_le_at_two (by linarith)
  have hd_ge : Real.log ((β + 1 / 2) / 2 - 1) ≤ d :=
    (SchoenfeldRH.P4.bounds (x := (β + 1 / 2) / 2) (by linarith)).1
  have harg_gt : Real.exp (2 * (M + C2 + Real.log Real.pi / 2 + 1)) < (β + 1 / 2) / 2 - 1 := by
    have hβ_ge : 4 * Real.exp (2 * (M + C2 + Real.log Real.pi / 2 + 1)) + 4 ≤ β := le_max_right _ _
    have hexp_pos : 0 < Real.exp (2 * (M + C2 + Real.log Real.pi / 2 + 1)) := Real.exp_pos _
    linarith
  have hlog_gt : 2 * (M + C2 + Real.log Real.pi / 2 + 1) < Real.log ((β + 1 / 2) / 2 - 1) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact harg_gt
  have hre_eq : (deriv riemannXi s / riemannXi s).re =
      -L.re + (1 / (β + 1 / 2) + 1 / (β - 1 / 2) - 1 / 2 * Real.log Real.pi + 1 / 2 * d) := by
    rw [hξ, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have hpos_terms : 0 < 1 / (β + 1 / 2) + 1 / (β - 1 / 2) := by
    have h1 : 0 < β + 1 / 2 := by linarith
    have h2 : 0 < β - 1 / 2 := by linarith
    positivity
  linarith

theorem nontrivialPosZerosData_of_RH (hRH : _root_.RiemannHypothesis) :
    RiemannHypothesis.NontrivialPosZerosData := by
  refine ⟨summable_inv_norm_sq_of_RH hRH, ?_⟩
  intro hfin
  have hsub : {ρ : ℂ | riemannXi ρ = 0} ⊆
      RiemannHypothesis.nontrivialPosZeros ∪
        (starRingEnd ℂ '' RiemannHypothesis.nontrivialPosZeros) ∪
        {(1 / 2 : ℂ)} := by
    intro ρ hρ
    obtain ⟨h0, h1⟩ := SchoenfeldRH.riemannXi_zero_re_mem hρ
    have hre := SchoenfeldRH.riemannXi_zero_re_of_RH hRH hρ
    have hζ := riemannZeta_eq_zero_of_riemannXi_eq_zero hρ
    rcases lt_trichotomy ρ.im 0 with him | him | him
    · left; right
      refine ⟨starRingEnd ℂ ρ, ?_, by simp⟩
      refine ⟨by simpa using h0, by simpa using h1, by simp; linarith, ?_⟩
      rw [riemannZeta_conj, hζ, map_zero]
    · right
      rw [Set.mem_singleton_iff]
      exact Complex.ext (by simpa using hre) (by simpa using him)
    · left; left
      exact ⟨h0, h1, him, hζ⟩
  have hfin_rhs : (RiemannHypothesis.nontrivialPosZeros ∪
      (starRingEnd ℂ '' RiemannHypothesis.nontrivialPosZeros) ∪
      {(1 / 2 : ℂ)}).Finite :=
    (hfin.union (hfin.image _)).union (Set.finite_singleton _)
  exact infinite_riemannXi_zeros_of_RH hRH (hfin_rhs.subset hsub)

/-- **Complete RH → Li Positivity Bridge**: Discharges `NontrivialPosZerosData` directly from
Mathlib's `RiemannHypothesis` via `SchoenfeldRH`, proving `RiemannHypothesis.li_criterion_rhs`
from `RiemannHypothesis` alone (which is in turn proved unconditionally by `grh-lean` ::
`riemannHypothesis`, audited at `https://math.mit.edu/~drew/shortgrh/`). -/
theorem li_criterion_rhs_of_riemannHypothesis (hRH : _root_.RiemannHypothesis)
    {n : ℕ} (hn : 0 < n) :
    0 < RiemannHypothesis.lambda n :=
  RiemannHypothesis.li_criterion_rhs_of_rh hRH
    (nontrivialPosZerosData_of_RH hRH) hn

/--
info: 'VerifyWithSchoenfeldRH.li_criterion_rhs_of_riemannHypothesis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VerifyWithSchoenfeldRH.li_criterion_rhs_of_riemannHypothesis

end VerifyWithSchoenfeldRH
