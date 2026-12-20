import Connes.GapFormal.FlowSlack

/-! costreuse.tex, the joint energy payment. Commutators for scalar
functional calculus, including pairs of different eigenbases. -/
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

open BridgeLift Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

variable (U : Op ι)

/-- Sum of squared commutators with all outcome projectors (sec:reuse). -/
def motion (P : Projectors A ι) (X : Op ι) :=
  ∑ i, sqF (X*P.E i-P.E i*X)

/-- The commutator sum is twice the energy lost by pinching (sec:reuse). -/
lemma motion_eq (P : Projectors A ι) (e : Xᴴ = X) :
    motion P X = 2*(tr (X*X)-tr (X*pinch P X)) := by
  have g (i : A) : dot (X*P.E i) (P.E i*X) = tr (X*(P.E i*X*P.E i)) := by
    rw [dot,conjTranspose_mul,e,(orth P i).star,← Matrix.mul_assoc,rotate _ X]
  simp only [motion,diff,sum_sub_distrib,sum_add_distrib,resolve_r,resolve_l,g,
    ← Finset.mul_sum,← tr_sum,pinch]
  rw [sqF,dot,e]
  ring

/-- A commutator of spectral functions acts by a scalar difference on each block (sec:reuse). -/
lemma fc_tile (f g : ℝ → ℝ) (i j : ι) :
    tile a b (fc a f*U-U*fc b g) i j =
      (f (eig a i) - g (eig b j)) • tile a b U i j := by
  rw [tile_sub]
  change (basis a).E i * (act a (f ∘ eig a)*U) * (basis b).E j -
    (basis a).E i * (U*act b (g ∘ eig b)) * (basis b).E j = _
  rw [← Matrix.mul_assoc,mul_act,Matrix.smul_mul,Matrix.smul_mul,← Matrix.mul_assoc _ U,
    Matrix.mul_assoc _ (act b _) ((basis b).E j),act_mul,Matrix.mul_smul,sub_smul]
  rfl

/-- The two transformed commutators share the untransformed squared norm (sec:reuse). -/
lemma comm_budget :
    sqF (fc a first*U-U*fc b first) + decay*sqF (fc a second*U-U*fc b second) ≤
      sqF (X*U-U*Y) := by
  rw [← Block.resolve a b,← Block.resolve a b (fc a second*U-U*fc b second),
    ← Block.resolve a b (X*U-U*Y)]
  simp only [Finset.mul_sum,← sum_add_distrib,fc_tile,tile_comm,Block.sq_scale,← mul_assoc,
    ← add_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (paired_lip (eig a i) (eig b j)) (sqF_nn _)

#print axioms motion_eq
#print axioms comm_budget
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
