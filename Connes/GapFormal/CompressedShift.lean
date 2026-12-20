import Connes.GapFormal.CommonEnergy

/-! Dinur/paper/costrest.tex, compressed action with the Grove W.
Use the coefficient matrix after applying the opposite square root. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

/-- Transpose the opposite action compressed by the residual square root (sec:inspect). -/
def shift (Y : Op κ) := (RW*Y*RW)ᵀ

omit [DecidableEq ι] in
/-- Compressed transpose preserves Hermitian symmetry (sec:inspect). -/
lemma shift_star {Y : Op κ} (h : Yᴴ = Y) : (shift n Y)ᴴ = shift n Y := by
  have a : (RW*Y*RW)ᴴ = RW*Y*RW := by
    rw [conjTranspose_mul,conjTranspose_mul,root_star,h,Matrix.mul_assoc]
  exact congrArg Matrix.transpose a

/-- Right action on a vector multiplies its coefficient matrix by the transpose (sec:inspect). -/
lemma rect_right (Y : Op κ) : rect ((BR).op Y *ᵥ v) = rect v * Yᵀ := by
  change rect (((1:Op ι) ⊗ₖ Y) *ᵥ v) = _
  rw [rect_mul,Matrix.one_mul]

/-- Left action on a vector multiplies its coefficient matrix on the left (sec:inspect). -/
lemma rect_left (X : Op ι) : rect ((AL).op X *ᵥ v) = X * rect v := by
  change rect ((X ⊗ₖ (1:Op κ)) *ᵥ v) = _
  rw [rect_mul,transpose_one,Matrix.mul_one]

/-- Difference of the two players' lifted actions on the input (sec:inspect). -/
def defect (X : Op ι) (Y : Op κ) := ((AL).op X - (BR).op Y) *ᵥ v
/-- Correction from the retained part of the opposite effect (sec:inspect). -/
def extra (Y : Op κ) := (BR).op (RW*Y*n.N) *ᵥ v

/-- Split the compressed action error into the weighted difference and correction (sec:inspect). -/
lemma split_shift {X : Op ι} {Y : Op κ} (e : Xᴴ = X) (h : Yᴴ = Y) :
    sqF (YT*X-shift n Y*YT) =
      N₂ ((BR).op RW *ᵥ defect v X Y + extra v n Y) := by
  rw [← adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    shift_star n h,e]
  let u := (BR).op RW *ᵥ v
  have a : rect v*RWᵀ = rect u := (rect_right v _).symm
  rw [a,conjTranspose_conjTranspose,shift,← rect_right,← rect_left,← rect_sub,rect_sq]
  apply congrArg
  have g : RW*Y*n.W = RW*Y-RW*Y*n.N := by
    change RW*Y*(1-n.N) = _
    rw [Matrix.mul_sub,Matrix.mul_one]
  unfold u defect extra
  rw [mulVec_mulVec,(Actor.apart X RW).eq,mulVec_mulVec,← map_mul,
    Matrix.mul_assoc _ RW RW,root_sq,g,map_sub,
    sub_mulVec,sub_mulVec,mulVec_sub,mulVec_mulVec,mulVec_mulVec,← map_mul]
  abel

#print axioms split_shift
end Grove
end MIPStar.GapFormal.ScalePrice
