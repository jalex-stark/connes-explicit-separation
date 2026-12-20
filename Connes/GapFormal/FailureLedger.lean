import Connes.GapFormal.ActivePrice

/-! Dinur/paper/costscaleprice.tex. A single quadratic upper bound
for the exact survival, energy, and batch prices on unnormalized input. -/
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

open Hash

/-- Separate the squared sum of root costs using fixed rational weights (sec:scaleprice). -/
lemma two_roots {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (√u+√v)^2 ≤ (3456/1000)*u + (1+1000/2456)*v := by
  have a := sq_nonneg ((2456/1000)*√u-√v)
  rw [sub_sq,mul_pow,sq_sqrt hu,sq_sqrt hv] at a
  rw [add_sq,sq_sqrt hu,sq_sqrt hv]
  linarith only [a]

variable {p j v l x r e k : ℝ}

set_option maxHeartbeats 3000000 in
/-- Combine survival, energy and charge bounds into the linear failure bound (sec:scaleprice). -/
theorem upper_bound (hp : 0 ≤ p) (hj : 0 ≤ j) (hv : 0 ≤ v) (hl : 0 ≤ l)
    (hw : 0 ≤ 2*p-2*v) (cost : Paid r v e k) (fail : x ≤ r+106/100*l)
    (h : k ≤ Bill.total p j v l)
    (g : e ≤ v+(√(2*p-2*v)+√(6*l))^2) : x ≤ upper p j v l := by
  have a := two_roots hw (show 0 ≤ 6*l by positivity)
  have b := two_roots (show 0 ≤ p-v by linarith) (show 0 ≤ 3*l by positivity)
  unfold Paid at cost
  norm_num [gain,coeff,β,t,θ,linearD,linearE] at cost
  norm_num [Bill.total,Bill.cost,a₁,b₁,q₁,c₀,G₀,w,α,ν,z₀,H₀,F₀,f₀,κ₀,θ,
    qP,qJ,credit,Fee.c,Fee.r,Fee.s,Fee.g,Fee.m,Fee.scale,Fee.d,β,lam,numerator,
    Scan.denominator,Prism.factor,chi] at h
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at b
  unfold upper
  linarith only [hp,hj,hv,hl,hw,cost,fail,h,g,a,b]

#print axioms upper_bound
end Bill
end Grove
end MIPStar.GapFormal.ScalePrice
