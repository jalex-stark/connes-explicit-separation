import Connes.GapFormal.ChargePrice

/-! Dinur/paper/costscaleprice.tex. Constants for the integrated
inequality with the actual 14.8 cutoff. All are rational. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
open Fee Real
namespace Bill

/-- Exponent of the integrated cutoff (sec:scaleprice). -/
def t : ℝ := 74/5
/-- Fraction used to split the penalty term (sec:scaleprice). -/
def z : ℝ := 274/1000
/-- Parameter retained in the integrated estimate (sec:scaleprice). -/
def keep : ℝ := 122/1000
/-- Ratio of the quadratic exponent to the cutoff exponent (sec:scaleprice). -/
def powerRatio := 2/t
/-- Rational lower bound on the integrated gain used here (sec:scaleprice). -/
def gain : ℝ := 38455/100000
/-- Charge multiplier before dividing by the sorted weight (sec:scaleprice). -/
def coeff := β^2*t/(2*(β-1)*(t-1))
/-- Scale of the combined incidence expense (sec:scaleprice). -/
def span := β^2*t^2/(t-1)
/-- Energy coefficient in the integrated inequality (sec:scaleprice). -/
def ce := mult/(2*θ)+(1-z)*lam/4
/-- Variance coefficient in the integrated inequality (sec:scaleprice). -/
def cv := (123/100)*(1-1/t)/β^2
/-- Joint coefficient of the two integrated contributions (sec:scaleprice). -/
def combined := (2*ce+cv)/t
/-- Linear price of twice the directional variance (sec:scaleprice). -/
def linearD : ℝ := 20023/1000
/-- Linear price of the energy (sec:scaleprice). -/
def linearE : ℝ := 1026/10000
/-- Directional deviation coefficient in the incidence correction (sec:scaleprice). -/
def varScale : ℝ := 5841/1000000
/-- Energy coefficient in the incidence correction (sec:scaleprice). -/
def energyScale : ℝ := 7368/1000000

/-- The gain used by the integrated estimate exceeds the final threshold in sec:scaleprice. -/
theorem gain_gt : (38452360 : ℝ)/100000000 < gain := by norm_num [gain]

/-- The chosen gain is positive (sec:scaleprice). -/
lemma gain_pos : 0 < gain := by norm_num [gain]
/-- The charge multiplier is positive (sec:scaleprice). -/
lemma coeff_pos : 0 < coeff := by norm_num [coeff,β,t]
/-- The integrated energy coefficient is positive (sec:scaleprice). -/
lemma ce_pos : 0 < ce := by norm_num [ce,mult,z,lam,θ]
/-- The integrated variance coefficient is positive (sec:scaleprice). -/
lemma cv_pos : 0 < cv := by norm_num [cv,t,β]
/-- The joint scale is positive (sec:scaleprice). -/
lemma span_pos : 0 < span := by norm_num [span,β,t]
/-- The linear energy price is positive (sec:scaleprice). -/
lemma linearE_pos : 0 < linearE := by norm_num [linearE]
/-- Evaluate the variance coefficient exactly (sec:scaleprice). -/
lemma cv_eq : cv = 4715000/16068397 := by norm_num [cv,t,β]
/-- The joint coefficient covers the variance coefficient (sec:scaleprice). -/
lemma joint : cv ≤ combined := by norm_num [combined,ce,mult,z,lam,θ,cv,t,β]
/-- The normalized charge multiplier is nonnegative (sec:scaleprice). -/
lemma bp : 0 ≤ coeff/θ := (div_pos coeff_pos θ_pos).le

/-- Linear trace estimate including the two scalar errors. Arguments are squared mass,
directional variance, pinching energy and trace charge (sec:scaleprice). -/
def Paid (r v e k : ℝ) : Prop :=
  gain*(r-e) ≤ (coeff/θ)*k + linearD*(2*v) + linearE*e

#print axioms gain_gt
#print axioms cv_eq
#print axioms joint
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
