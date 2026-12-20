import Connes.GapFormal.Pinch

/-! Dinur/paper/costcoherent.tex eq:coherent. The diagonal
comparison is exact up to dropping the opposite readout. -/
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

/-- Coarsening by a finite visible report (eq:coherent). -/
def coarse := BridgeHybrid.group C f

/-- Left multiplication by a coarse effect selects exactly its fine outcomes (eq:coherent). -/
lemma coarse_fine (a : A) (p : P) :
    (coarse C f).E a * C.E p = if f p = a then C.E p else 0 :=
  BridgeHybrid.part_mul C f a p

/-- Right multiplication by a coarse effect selects exactly its fine outcomes (eq:coherent). -/
lemma fine_coarse (p : P) (a : A) :
    C.E p * (coarse C f).E a = if f p = a then C.E p else 0 := by
  have e := congrArg Matrix.conjTranspose (coarse_fine C f a p)
  rw [conjTranspose_mul,proj_star,proj_star] at e
  rw [e]
  split <;> simp only [proj_star,conjTranspose_zero]

/-- Expand a coarse slice of the pinched matrix over its fiber (eq:coherent). -/
lemma coarse_pinch (a : A) (R : Op ι) :
    (coarse C f).E a * pinch C R * (coarse C f).E a =
      ∑ p, if f p = a then C.E p * R * C.E p else 0 := by
  rw [pinch,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [← Matrix.mul_assoc _ _ (C.E p),← Matrix.mul_assoc,coarse_fine,Matrix.mul_assoc _ (C.E p),
    fine_coarse]
  split <;> simp

omit [DecidableEq ι] in
/-- Evaluate the energy after successive right projections by a trace (eq:coherent). -/
lemma project_norm (Y : Matrix κ ι ℂ) {D R : Op ι} (hd : Orth D) (hr : Orth R) :
    sqF (Y*D*R) = tr (Yᴴ*Y*(D*R*D)) := by
  rw [square_right hr,conjTranspose_mul,hd.star]
  rw [← Matrix.mul_assoc (Y*D*R) D,cycle]
  simp only [Matrix.mul_assoc]

variable (Y : Matrix κ ι ℂ) (R : A → Op ι) (hr : ∀ a, Orth (R a))
include hr

/-- Express the diagonal comparison as a sum of fine projected energies (eq:coherent). -/
lemma diagonal (a : A) :
    tr (Yᴴ*Y*((coarse C f).E a * pinch C (R a) * (coarse C f).E a)) =
      ∑ p, if f p = a then sqF (Y*C.E p*R (f p)) else 0 := by
  rw [coarse_pinch,Matrix.mul_sum,tr_sum]
  refine sum_congr rfl fun p _ => ?_
  split
  · rename_i e
    rw [project_norm Y (orth C p) (hr _),e]
  · simp [tr]

/-- Remove the opposite readout to upper-bound the diagonal term (eq:coherent). -/
theorem diagonal_bound [DecidableEq κ] (B : Projectors A κ) :
    ∑ a, tr ((B.E a*Y)ᴴ*(B.E a*Y)*
      ((coarse C f).E a * pinch C (R a) * (coarse C f).E a)) ≤
    ∑ p, sqF (Y*C.E p*R (f p)) := by
  simp_rw [diagonal C f _ R hr]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  rw [sum_eq_single (f p)]
  · rw [if_pos rfl,Matrix.mul_assoc (B.E (f p)) Y,Matrix.mul_assoc (B.E (f p))]
    exact proj_left (orth B (f p)) _
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

#print axioms coarse_pinch
#print axioms project_norm
#print axioms diagonal_bound
end MIPStar.GapFormal.HS
