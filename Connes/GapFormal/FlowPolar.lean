import Connes.GapFormal.FlowPositive

/-! costflow.tex eq:variational. Polar reduction for arbitrary left perturbations. -/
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

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable {Y : Op ι} (p : Polar Y)

/-- The polar factor is also contractive on the other side (eq:variational). -/
lemma co_contract : p.V*p.Vᴴ ≤ 1 := by
  have h := add_nonneg (gram_nn (1-p.V*p.Vᴴ))
    ((sub_nonneg.mpr p.contract).posSemidef.mul_mul_conjTranspose_same p.V).nonneg
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose] at h
  apply sub_nonneg.mp
  convert h using 1
  noncomm_ring

/-- Recover the positive factor from the original matrix and the polar factor (eq:variational). -/
lemma recover : Yᴴ*p.V = p.X := by
  apply sub_eq_zero.mp
  apply Optimize.frobenius_zero
  have e : dot (Yᴴ*p.V) p.X = sqF Y := by
    rw [dot,conjTranspose_mul,conjTranspose_conjTranspose,rotate,← Matrix.mul_assoc,
      p.starred]
    rfl
  have g := HS.right (co_contract p) Yᴴ
  rw [adj] at g
  refine le_antisymm ?_ (sqF_nn _)
  rw [diff,e,p.square]
  linarith only [g,sqF_nn (Yᴴ*p.V-p.X)]

/-- Compress the entire common action by the polar factor (eq:variational). -/
def compressAll (V : Action F ι) : Action F ι := fun x i => p.compress (V x i)

/-- Polar compression preserves feasibility of the common action (eq:variational). -/
lemma compress_valid {V : Action F ι} (h : Valid V) : Valid (compressAll p V) where
  pos x i := p.compress_nn (h.pos x i)
  cap x := by
    simpa only [compressAll,Polar.compress,Matrix.mul_sum,Matrix.sum_mul]
      using p.compress_le (h.cap x)

#print axioms co_contract
#print axioms recover
#print axioms compress_valid
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
