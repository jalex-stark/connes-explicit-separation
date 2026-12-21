import Connes.Dinur.TrialCost

/-! Direct scalar trial combining variation and measured terms before linearization. -/
namespace MIPStar.Connes.Dinur.Transfer
open Real CountLaw
noncomputable section

/-- y is the mean squared norm in the independent law, including variation.
The direct operator estimate has already been charged against both kinds
of trials in d. All quantities allow subnormalization. -/
structure DirectTrial (r : Rates) (a : Price) (p q m : ℝ) where
  y : ℝ
  d : ℝ
  yn : 0 ≤ y
  dn : 0 ≤ d
  cost : r.gap*y ≤ a.h*(p-q)+a.t*d
  covariance : m*(p-y)^2 ≤ r.var*(p*(1-p))
  entropy : m*d ≤ 2*(-p*log p)

end
end MIPStar.Connes.Dinur.Transfer
