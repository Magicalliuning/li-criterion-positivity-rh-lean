module

public import LiCriterionPositivity
public import VerifyWithSchoenfeldRH

/-!
# Palomar Solution: Li's Criterion Positivity (`RiemannHypothesis.li_criterion_rhs`) under RH
-/

public section

namespace RiemannHypothesis

theorem li_criterion_rhs_of_riemannHypothesis (hRH : _root_.RiemannHypothesis)
    {n : ℕ} (hn : 0 < n) :
    0 < lambda n :=
  VerifyWithSchoenfeldRH.li_criterion_rhs_of_riemannHypothesis hRH hn

end RiemannHypothesis

end
