import Connes.GapFormal.CoherentBound

/-! Dinur/paper/costcoherent.tex eq:off. Account for the omitted
blocks using the Hilbert-Schmidt orthogonal projection onto a
measurement's diagonal. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
open Connes.Dinur.BridgePath
variable {P A : Type} [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq ι]
  (C : Projectors P ι) (f : P → A)

/-- Resolve pinched energy into its diagonal blocks (eq:off). -/
lemma diag_sum (X : Op ι) :
    sqF (pinch C X) = ∑ i, sqF (C.E i*X*C.E i) := by
  rw [← resolve_r C (pinch C X)]
  simp only [pinch_right]

/-- Pinching twice has the same effect as pinching once (eq:off). -/
lemma diag_id (X : Op ι) : pinch C (pinch C X) = pinch C X := by
  apply BridgeWalsh.proj_ext C
  intro i
  rw [pinch_right,pinch_left,Matrix.mul_assoc _ _ (C.E i),C.proj,pinch_right]

/-- Removing diagonal blocks twice leaves the same remainder (eq:off). -/
lemma off_id (X : Op ι) : off C (off C X) = off C X := by
  have e : pinch C (off C X) = 0 := by simp only [pinch,off_block,sum_const_zero]
  rw [show off C (off C X) = off C X - pinch C (off C X) from rfl,e,sub_zero]

/-- Pairing with the pinched matrix gives its squared norm (eq:off). -/
lemma diag_dot (X : Op ι) : dot X (pinch C X) = sqF (pinch C X) := by
  rw [diag_sum,dot,pinch,Matrix.mul_sum,tr_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [square_right (orth C i),conjTranspose_mul,proj_star,
    rotate _ (Xᴴ*C.E i)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Xᴴ (C.E i) (C.E i),C.proj]

/-- Pinching and deleting the diagonal give a Pythagorean decomposition (eq:off). -/
theorem off_sq (X : Op ι) : sqF (off C X) = sqF X - sqF (pinch C X) := by
  rw [off,diff,diag_dot]
  ring

/-- A finer pinching already fixes every coarser block (eq:off). -/
lemma nested (X : Op ι) : pinch (coarse C f) (pinch C X) = pinch C X := by
  apply BridgeWalsh.proj_ext (coarse C f)
  intro a
  rw [pinch_right]
  exact coarse_fix C X f a

/-- Lost mass for the fine and the coarse measurement (eq:off). -/
theorem nested_loss (X : Op ι) :
    sqF (off (coarse C f) X) + (∑ a, sqF (tile C f (off C X) a)) = sqF (off C X) := by
  have he : off (coarse C f) (off C X) = off (coarse C f) X := by
    have h : pinch (coarse C f) (off C X) = pinch (coarse C f) X - pinch C X := by
      conv_rhs => rhs; rw [← nested C f X]
      simp only [off,pinch,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]
    rw [off,h,off,off]
    abel
  rw [← he,off_sq,diag_sum]
  unfold tile
  ring

#print axioms off_sq
#print axioms nested_loss
end MIPStar.GapFormal.HS
