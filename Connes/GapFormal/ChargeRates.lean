import Connes.GapFormal.WordVolume
import Connes.GapFormal.EnergyPrice

/-! Dinur/paper/costbatch.tex and costscaleprice.tex. Rational
ceilings for the fixed 14.8-power decoder. Here H is twice the H in
the paper, corresponding to charging one shared squared discrepancy. -/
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

/-- Weight in the sorted estimate (sec:ramp). -/
def θ : ℝ := 49/100
/-- Rational coefficient used to charge successful labels (sec:ramp). -/
def κ₀ : ℝ := 43356/100000
/-- Coefficient before the variance deduction (sec:ramp). -/
def c₀ : ℝ := 99103/10000
/-- Multiplier in the integrated energy coefficient (sec:ramp). -/
def mult : ℝ := 152049/100000
/-- Initial coefficient combining the two penalties (sec:ramp). -/
def f₀ := β - 1 + lam/2
/-- Success coefficient after the rational estimate (sec:ramp). -/
def F₀ := f₀ * κ₀
/-- Weighted success price (sec:ramp). -/
def G₀ := θ * F₀
/-- Variance price after the geometric deduction (sec:ramp). -/
def a₁ := c₀ - lam * Fee.d / 2
/-- Negative coefficient of the following variance term (sec:ramp). -/
def b₁ := -lam/2
/-- Initial weight of the geometric law (sec:ramp). -/
def w := 1 - α
/-- Price of variance at the initial step (sec:ramp). -/
def q₁ := w*a₁
/-- Net variance coefficient in the geometric tail (sec:ramp). -/
def u := a₁ + b₁/α
/-- Price assigned to the shared squared word discrepancy (sec:ramp). -/
def H₀ : ℝ := 44059/10000
/-- Companion coefficient from the weighted square bound (sec:ramp). -/
def z₀ := G₀*H₀/(H₀-G₀)

/-- The initial weight is positive (sec:ramp). -/
lemma w_pos : 0 < w := sub_pos.mpr alpha_lt
/-- The adjusted variance price is positive (sec:ramp). -/
lemma a_pos : 0 < a₁ := by norm_num [a₁,c₀,Fee.d,lam,β]
/-- The following variance term has negative coefficient (sec:ramp). -/
lemma b_neg : b₁ < 0 := by norm_num [b₁,lam]
/-- The initial variance price is positive (sec:ramp). -/
lemma q_pos : 0 < q₁ := mul_pos w_pos a_pos
/-- The weighted success price is positive (sec:ramp). -/
lemma g_pos : 0 < G₀ := by norm_num [G₀,θ,F₀,f₀,κ₀,β,lam]
/-- The sorted weight is positive (sec:ramp). -/
lemma θ_pos : 0 < θ := by norm_num [θ]
/-- The discrepancy price strictly exceeds the success price (sec:ramp). -/
lemma hg : G₀ < H₀ := by norm_num [G₀,H₀,θ,F₀,f₀,κ₀,β,lam]
/-- The tail variance coefficient is positive (sec:ramp). -/
lemma u_pos : 0 < u := by norm_num [u,a₁,b₁,c₀,α,ν,Fee.d,lam,β]
/-- The companion coefficient is positive (sec:ramp). -/
lemma z_pos : 0 < z₀ :=
  div_pos (mul_pos g_pos (g_pos.trans hg)) (sub_pos.mpr hg)
/-- The initial variance price covers the success price (sec:ramp). -/
lemma g_le : G₀ ≤ q₁ := by norm_num [G₀,θ,F₀,f₀,κ₀,q₁,w,α,ν,a₁,c₀,Fee.d,lam,β]
/-- Check the geometric comparison at the first step (sec:ramp). -/
lemma head_le : α*(u+H₀) ≤ a₁ := by
  norm_num [u,H₀,a₁,b₁,c₀,α,ν,Fee.d,lam,β]
/-- Check the comparison on the remaining tail (sec:ramp). -/
lemma tail_le : α*(u+H₀) ≤ u := by
  norm_num [u,H₀,a₁,b₁,c₀,α,ν,Fee.d,lam,β]
/-- Recover the negative variance coefficient when shifting the tail (sec:ramp). -/
lemma unroll : α*u = α*a₁ + b₁ := by
  rw [u,mul_add,mul_div_cancel₀ _ alpha_pos.ne']
/-- The geometric weight times the mean length gives the discount (sec:ramp). -/
lemma wait : (1-α)*Fee.d = α := by norm_num [α,ν,Fee.d,lam,β]

#print axioms head_le
#print axioms tail_le
#print axioms g_le
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
