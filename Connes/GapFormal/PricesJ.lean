import Connes.GapFormal.JointPenalty

/-! Dinur/paper/costrest.tex sec:inspect and costscaleprice.tex
sec:scaleprice. Parameters inherited by the final batch calculation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Channel
open Leakage Hash
namespace Fee

/-- Weight of the scalar test (sec:inspect). -/
def m : ℝ := 351/1000
/-- Coefficient of the linear scalar loss in the matrix test (sec:inspect). -/
def r : ℝ := 2530/1000
/-- Coefficient reserved for the paired credit (sec:inspect). -/
def g : ℝ := 347/1000
/-- Fraction of the correction used in the matrix test (sec:inspect). -/
def η : ℝ := 697/1000
/-- Off-diagonal entry of the auxiliary positive matrix (sec:inspect). -/
def b₀ : ℝ := -172/1000
/-- Lower diagonal entry of the auxiliary positive matrix (sec:inspect). -/
def d₀ : ℝ := 2265/1000

/-- Parameter in the two penalty estimates (sec:inspect). -/
def β : ℝ := 1977/1000
/-- Weight used to convert the penalty estimate to a discount (sec:inspect). -/
def lam : ℝ := 2610/1000
/-- Penalty ratio determined by the weight and the excess over one (sec:inspect). -/
def d := lam / (2*(β-1))
/-- Normalization for the penalty ratio (sec:inspect). -/
def ν := 1+d
/-- Discount after normalization (sec:inspect). -/
def α := d / ν
/-- Batch weight corrected for the collision probability (sec:inspect). -/
def scale := (1-m)/(1-chi)
/-- Linear coefficient in the joint leakage bound (sec:inspect). -/
def s := numerator/(Scan.denominator*scale)
/-- Coefficient of the retained square in the joint leakage bound (sec:inspect). -/
def K₀ := 4/(Scan.denominator*scale^2)
/-- Linear price including both penalty terms (sec:inspect). -/
def c := s + 2*d
/-- Excess total weight from the collision correction (sec:inspect). -/
def ε := scale*chi
/-- Coefficient of the remaining scalar square (sec:inspect). -/
def ℓ := g*m/(1-m)
/-- Price for one scalar endpoint (sec:inspect). -/
def qP := ((c+2)*m-r)/2
/-- Price of the batch failure (sec:inspect). -/
def qJ := (c+2)*scale
/-- Credit for the paired test (sec:inspect). -/
def credit := g*m

/-- The scalar weight is positive (sec:inspect). -/
lemma m_pos : 0 < m := by norm_num [m]
/-- The scalar weight leaves room for the batch (sec:inspect). -/
lemma m_lt : m < 1 := by norm_num [m]
/-- The corrected batch weight is positive (sec:inspect). -/
lemma sc_pos : 0 < scale := by norm_num [scale,m,chi]
/-- The joint leakage denominator is positive (sec:inspect). -/
lemma den_pos : 0 < Scan.denominator := by norm_num [Scan.denominator,Prism.factor,chi]
/-- The penalty ratio is positive (sec:inspect). -/
lemma d_pos : 0 < d := by norm_num [d,lam,β]
/-- The linear leakage coefficient is positive (sec:inspect). -/
lemma s_pos : 0 < s := div_pos (by norm_num [numerator,chi]) (mul_pos den_pos sc_pos)
/-- The square correction has positive coefficient (sec:inspect). -/
lemma K_pos : 0 < K₀ := div_pos (by norm_num) (mul_pos den_pos (pow_pos sc_pos 2))
/-- The matrix test uses a positive fraction at most one (sec:inspect). -/
lemma eta_range : 0 < η ∧ η ≤ 1 := by norm_num [η]
/-- Total weight includes exactly the collision correction (sec:inspect). -/
lemma rate : m + scale = 1+ε := by norm_num [scale,m,ε,chi]
/-- The prices are positive and the scalar price covers half the credit (sec:inspect). -/
lemma prices : credit/2 ≤ qP ∧ 0 < qJ ∧ 0 < credit := by
  norm_num [qP,qJ,credit,c,g,r,d,lam,β,s,numerator,Scan.denominator,scale,m,chi,Prism.factor]

#print axioms rate
#print axioms prices
end Fee
end MIPStar.GapFormal.ScalePrice.Channel
