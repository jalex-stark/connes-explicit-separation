import Connes.GapFormal.ArcSym

/-! costfirst.tex. Enlarge the original players without altering a single cell. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open Enlarge
variable [Fintype L] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (l : Dilation L ι ι) (r' : Dilation L κ κ)
  (u : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)

/-- Regard a projective measurement as complete on its current space (sec:intermediate). -/
def fullLens : Lens A ι where
  toProjectors := P
  cut := 1
  hermitian := conjTranspose_one
  twice := Matrix.one_mul _
  commute _ := by rw [Matrix.one_mul,Matrix.mul_one]

/-- Extend a projective measurement along the fixed isometry (sec:intermediate). -/
def grow := (extend l (Classical.arbitrary A) (fullLens P)).toProjectors

/-- Compressing an extended outcome recovers its original projector (sec:intermediate). -/
lemma compress (a : A) : l.Wᴴ*(grow l P).E a*l.W = P.E a :=
  compressed _ _ _ a

/-- Enlarging both sides preserves every comparison event (sec:intermediate). -/
lemma same_event (b : A → B → Bool) :
    event (Enlarge.vec l r' u) (grow l P) (grow r' Q) b = event u P Q b := by
  simp only [event,Enlarge.vec,pair_factor,compress]

/-- Restricted disagreement costs are unchanged by enlargement (sec:intermediate). -/
lemma same_err {J : Type} [DecidableEq J]
    (s : A → Bool) (t : B → Bool) (f : A → J) (g : B → J) :
    err (Enlarge.vec l r' u) (grow l P) (grow r' Q) s t f g = err u P Q s t f g :=
  same_event ..

/-- Reversal and enlargement commute after exchanging the isometries (sec:intermediate). -/
lemma reverse_vec : reverse (Enlarge.vec l r' u) = Enlarge.vec r' l (reverse u) := by
  funext i
  unfold reverse Enlarge.vec Matrix.mulVec dotProduct
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun j => ?_
  rcases j with ⟨j,k⟩
  simp [kroneckerMap_apply,mul_comm]

#print axioms same_event
#print axioms reverse_vec
end MIPStar.GapFormal.ScalePrice.First.Arc
