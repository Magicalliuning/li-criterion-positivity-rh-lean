import LiCriterionPositivity

namespace Audit

/-- Exact verbatim check of the positivity direction of `RiemannHypothesis.li_criterion_rhs`
from `google-deepmind/formal-conjectures` (`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`)
under explicit `_root_.RiemannHypothesis` and `NontrivialPosZerosData`.
See `VerifyWithSchoenfeldRH.lean` for the unconditional composition with `SchoenfeldRH` and
`grh-lean` (`grh-compact`) discharging both hypotheses. -/
theorem li_criterion_rhs_of_rh (hRH : _root_.RiemannHypothesis)
    (hData : RiemannHypothesis.NontrivialPosZerosData) {n : ℕ} (hn : 0 < n) :
    0 < RiemannHypothesis.lambda n :=
  RiemannHypothesis.li_criterion_rhs_of_rh hRH hData hn

/-- info: 'Audit.li_criterion_rhs_of_rh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Audit.li_criterion_rhs_of_rh

end Audit
