import Connes.GapFormal.EdgeCharge

/-! Dinur/paper/costweighted.tex eq:bothprice. Real spectral coordinates
of the vectors ξ, Zξ, Ux, Uδ. The Schur numerator is scaled by the
positive determinant and the two positive spectral denominators. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

namespace Fee

/-- Leading entry of the auxiliary quadratic form (eq:bothprice). -/
def A₀ := s*m-r
/-- First diagonal entry of the completed quadratic form (eq:bothprice). -/
def h₁ := A₀ + K₀*m^2+ℓ
/-- Off-diagonal entry of the completed quadratic form (eq:bothprice). -/
def h₂ := b₀ + ℓ
/-- Second diagonal entry of the completed quadratic form (eq:bothprice). -/
def h₃ := d₀ + ℓ
/-- Determinant used in the Schur complement (eq:bothprice). -/
def determinant := h₁*h₃-h₂^2
/-- Denominator of the single survival weight (eq:bothprice). -/
def shift (t : ℝ) := 1+d*t
/-- Numerator of the scalar price (eq:bothprice). -/
def polyP (t : ℝ) := c*t-d*t^2
/-- Coordinate after the shifted survival operator (eq:bothprice). -/
def mulX (t i j : ℝ) := (1-t)*i+j
/-- Coordinate after also applying the geometric weight (eq:bothprice). -/
def eigenX (t i j : ℝ) := weight t*mulX t i j

variable (t i j a b : ℝ)

/-- Scalar test on one real component in a spectral direction (eq:bothprice). -/
def test :=
  let x := eigenX t i j
  let y := i-x
  margin t*i^2 - 2*(1-t)*frac t*i*j - frac t*j^2 + rateZ*cap t*j^2 +
    A₀*a^2 + 2*b₀*a*b + d₀*b^2 - 2*(r+b₀)*a*y - (r+d₀)*b*y +
    K₀*(t*x-m*a)^2 + ℓ*(t*i-a-b)^2

/-- First scaled coordinate of the linear term in the Schur complement (eq:bothprice). -/
def u₁ :=
  (r+b₀)*(shift t*i-mulX t i j) + K₀*m*t*mulX t i j + ℓ*t*i*shift t
/-- Second scaled coordinate of the linear term in the Schur complement (eq:bothprice). -/
def u₂ := (r+d₀)*(shift t*i-mulX t i j)/2 + ℓ*t*i*shift t

/-- Part independent of the two auxiliary coordinates after clearing denominators (eq:bothprice). -/
def fixed :=
  ((c*t*den t-(1-t)^2*polyP t)*i^2 - 2*(1-t)*polyP t*i*j - polyP t*j^2)*(shift t)^2 +
    den t*(K₀*(t*mulX t i j)^2 + ℓ*(t*i*shift t)^2)

/-- Multiply by det(H), (1+de) and (1+dt)², leaving out the cap (eq:bothprice). -/
def cleared := fixed t i j*determinant -
  den t*(h₃*(u₁ t i j)^2-2*h₂*u₁ t i j*u₂ t i j+h₁*(u₂ t i j)^2)

/-- Cleared coefficient of the inverse edge contribution (eq:bothprice). -/
def extra := den t*(shift t)^2*determinant*rateZ

/-- Check positivity of the auxiliary two by two matrix (eq:bothprice). -/
lemma ab_ok : 0 < A₀ ∧ 0 < d₀ ∧ b₀^2 < A₀*d₀ := by
  norm_num [A₀,d₀,b₀,s,r,m,scale,numerator,Scan.denominator,chi,Prism.factor]

/-- Check positivity of the completed two by two matrix (eq:bothprice). -/
lemma hh_ok : 0 < h₁ ∧ 0 < h₃ ∧ 0 < determinant := by
  norm_num [determinant,h₁,h₂,h₃,ℓ,A₀,d₀,b₀,s,K₀,r,m,g,scale,numerator,
    Scan.denominator,chi,Prism.factor]

/-- The single survival denominator is positive (eq:bothprice). -/
lemma shift_pos (h : 0 ≤ t) : 0 < shift t := by
  unfold shift
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg d_pos.le h)

#print axioms ab_ok
#print axioms hh_ok
end Fee
end Channel
end MIPStar.GapFormal.ScalePrice
