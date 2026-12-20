import Connes.GapFormal.RawIntegral
import Connes.GapFormal.FailurePrice

/-! costfirst.tex. Close the first-game feedback loop with J=P and K=21. -/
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
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Hash
variable {p v l x r e k : ℝ}

/-- Feedback coefficient in the raw active estimate (sec:intermediate). -/
def slope : ℝ := 4/1000

/-- Solve the active bound for prediction error at the raw slope (sec:intermediate). -/
lemma active_cost (hp : 0 ≤ p) (hx : 0 ≤ x) (hl : 0 ≤ l)
    (a : (1-slope)*√l ≤ √(2*p)+slope*√x) :
    l ≤ 232/100*p + 18/100000*x := by
  have q := pow_le_pow_left₀ (mul_nonneg (by norm_num [slope]) (sqrt_nonneg _)) a 2
  have w := sq_nonneg (13/100*√(2*p) - slope*√x)
  rw [mul_pow,sq_sqrt hl,add_sq,mul_pow,sq_sqrt hx,sq_sqrt (by positivity)] at q
  rw [sub_sq,mul_pow,mul_pow,sq_sqrt hx,sq_sqrt (by positivity)] at w
  norm_num [slope] at q w
  linarith only [q,w,hp,hx]

set_option maxHeartbeats 3000000 in
/-- Eliminate the errors to obtain twice the squared factor 21 times point loss
(sec:intermediate). -/
theorem bound (hp : 0 ≤ p) (hv : 0 ≤ v) (hl : 0 ≤ l) (hx : 0 ≤ x)
    (hw : 0 ≤ 2*p-2*v) (cost : Raw.Paid r v e k) (fail : x ≤ r+106/100*l)
    (h : k ≤ Bill.total p p v l)
    (g : e ≤ v+(√(2*p-2*v)+√(6*l))^2)
    (f : (1-slope)*√l ≤ √(2*p)+slope*√x) : x ≤ 2*21^2*p := by
  have a := Bill.two_roots hw (show 0 ≤ 6*l by positivity)
  have b := Bill.two_roots (show 0 ≤ p-v by linarith) (show 0 ≤ 3*l by positivity)
  have c := active_cost hp hx hl f
  unfold Raw.Paid at cost
  norm_num [gain,coeff,β,t,θ] at cost
  norm_num [Bill.total,Bill.cost,a₁,b₁,q₁,c₀,G₀,w,α,ν,z₀,H₀,F₀,f₀,κ₀,θ,
    qP,qJ,credit,Fee.c,Fee.r,Fee.s,Fee.g,Fee.m,Fee.scale,Fee.d,β,lam,numerator,
    Scan.denominator,Prism.factor,chi] at h
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3)] at b
  have q : x ≤ 501*p+76*v+109*l := by
    linarith only [hp,hv,hl,hw,cost,fail,h,g,a,b]
  linarith only [q,c,hp,hw]

#print axioms active_cost
#print axioms bound
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
