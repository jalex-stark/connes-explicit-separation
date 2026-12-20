import Connes.GapFormal.DiagonalPart
import Connes.GapFormal.MeanRoots

/-! Dinur/paper/costcoherent.tex eq:coherent. Resolve ordered
off-diagonal pairs in every coarsened projection. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]
open Connes.Dinur.BridgePath
variable {P A : Type} [DecidableEq P] [Fintype P] [Fintype A] [DecidableEq A] [DecidableEq ι]
  (C : Projectors P ι) (f : P → A)

/-- Block supported on a common coarse outcome (eq:coherent). -/
def tile (X : Op ι) (a : A) :=
  (coarse C f).E a * X * (coarse C f).E a

omit [DecidableEq P] in
/-- Every ordered pair is counted once, precisely on a collision (eq:coherent). -/
theorem ordered (Y : A → Op ι) :
    ∑ a, sqF (tile C f (Y a) a) =
    ∑ p, ∑ q, if f q = f p then sqF (C.E q * (Y (f p) * C.E p)) else 0 := by
  simp only [tile,coarse,group_r]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (f p)]
  · rw [if_pos rfl,Matrix.mul_assoc,group_l]
  · intro b _ hb
    rw [if_neg (Ne.symm hb)]
  · simp

/-- The off-diagonal part preserves unequal blocks and deletes equal blocks (eq:coherent). -/
lemma off_entry (Y : Op ι) (p q : P) :
    C.E q * (off C Y * C.E p) = if q = p then 0 else C.E q * (Y*C.E p) := by
  by_cases h : q = p
  · rw [h,← Matrix.mul_assoc,off_block,if_pos rfl]
  · rw [if_neg h,off_right,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub,
      Matrix.mul_one,proj_orthogonal C q p h,sub_zero,Matrix.mul_assoc]

omit [DecidableEq ι] in
/-- The zero operator has zero Hilbert–Schmidt energy (eq:coherent). -/
lemma zero_sq : sqF (0 : Op ι) = 0 := by simp [sqF,dot,tr]

/-- Sum coarse off-diagonal energies over distinct ordered pairs with the same label
(eq:coherent). -/
theorem off_ordered (Y : Op ι) :
    ∑ a, sqF (tile C f (off C Y) a) =
    ∑ p, ∑ q, if q ≠ p ∧ f q = f p then sqF (C.E q * (Y*C.E p)) else 0 := by
  rw [ordered C f (fun _ => off C Y)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [off_entry]
  by_cases h : q = p <;> simp [h,zero_sq]

/-- Resolve the off-diagonal product with a pinched right factor into ordered blocks
(eq:coherent). -/
theorem off_right_ordered (Y : Op ι) (R : A → Op ι) :
    ∑ a, sqF (tile C f (off C (R a)*pinch C Y) a) =
    ∑ p, ∑ q, if q ≠ p ∧ f q = f p then
      sqF (C.E q * (R (f p)*(C.E p * Y * C.E p))) else 0 := by
  rw [ordered C f (fun a => off C (R a)*pinch C Y)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_assoc (off _ _),pinch_right]
  by_cases h : q = p
  · rw [h,if_pos rfl,if_neg (by simp)]
    simp only [← Matrix.mul_assoc,off_block,Matrix.zero_mul,zero_sq]
  · have he := off_entry C (R (f p)) p q
    rw [if_neg h,← Matrix.mul_assoc,← Matrix.mul_assoc] at he
    simp only [← Matrix.mul_assoc,he,h,ne_eq,not_false_eq_true,true_and]

#print axioms ordered
#print axioms off_ordered
#print axioms off_right_ordered
end MIPStar.GapFormal.HS
