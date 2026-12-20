import Connes.GapFormal.ReadChange

/-! Dinur/paper/costpacked.tex, grouping the array after replacing
its second fine projector by the measured summary. -/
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

open Real

/-- Expand a coarse array of energies using its fine outcomes (sec:packed). -/
lemma group_array (X : A → Matrix ι κ ℂ) :
    ∑ a, sqF ((coarse C f).E a*X a) = ∑ p, sqF (C.E p*X (f p)) := by
  simp only [coarse,group_l]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (f p)]
  · rw [if_pos rfl]
  · intro a _ ha
    rw [if_neg (Ne.symm ha)]
  · simp

variable (X : Op ι) (R : A → Op ι)

/-- Read the diagonal energy array from the pinched matrix and coarse labels (sec:packed). -/
theorem diagonal_array :
    ∑ a, sqF (pinch C X*(coarse C f).E a*R a) =
    ∑ p, sqF (C.E p*X*C.E p*R (f p)) := by
  have e := group_array C f (fun a => pinch C X*(coarse C f).E a*R a)
  simp only [← Matrix.mul_assoc,pinch_left] at e
  have h (p) : C.E p*X*C.E p*(coarse C f).E (f p) = C.E p*X*C.E p := by
    rw [Matrix.mul_assoc _ (C.E p),fine_coarse,if_pos rfl]
  have hr (a) : (coarse C f).E a*pinch C X*(coarse C f).E a =
      pinch C X*(coarse C f).E a := coarse_fix C X f a
  simpa only [hr,h] using e

/-- Reinsert the surviving off-diagonal blocks only (sec:packed). -/
theorem change_fine (hr : ∀ a, Orth (R a)) :
    √(∑ p, sqF (C.E p*X*C.E p*R (f p))) ≤
    √(∑ a, sqF (X*(coarse C f).E a*R a))+√(∑ a, sqF (tile C f (off C X) a)) := by
  rw [← diagonal_array C f X R]
  refine sum_triangle (fun a => sqF_nn _) (fun a => sqF_nn _) ?_
  intro a
  rw [← coarse_fix C X f a]
  have e := pay_diff (tile C f (pinch C X) a*R a) (tile C f X a*R a)
  rw [← Matrix.sub_mul,show tile C f X a - tile C f (pinch C X) a =
    tile C f (off C X) a by rw [tile,tile,tile,off,Matrix.mul_sub,Matrix.sub_mul]] at e
  refine e.trans ?_
  gcongr
  · rw [tile,Matrix.mul_assoc (coarse C f |>.E a),Matrix.mul_assoc (coarse C f |>.E a)]
    exact proj_left (orth _ _) _
  · exact proj_right (hr a) _

variable [DecidableEq κ] {Y : Matrix κ ι ℂ}

/-- Bound the return to the original readout using its mismatch and surviving off-diagonal blocks
(sec:packed). -/
theorem Polar.return_cost (p : Polar Y) (hr : ∀ a, Orth (R a))
    (D : Projectors A κ) :
    √(∑ i, sqF (C.E i*p.X*C.E i*R (f i))) ≤
    (√(∑ a, sqF (D.E a*Y*R a))+√(2*wrong D (coarse C f) Y))+
    √(∑ a, sqF (tile C f (off C p.X) a)) := by
  refine (change_fine C f p.X R hr).trans (add_le_add_left ?_ _)
  simp only [Matrix.mul_assoc p.X,p.remove]
  simp only [← Matrix.mul_assoc]
  exact incoming_change D (coarse C f) Y R hr

#print axioms diagonal_array
#print axioms change_fine
#print axioms Polar.return_cost
end MIPStar.GapFormal.HS
