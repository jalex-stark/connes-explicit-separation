import Connes.GapFormal.OffControl

/-! Dinur/paper/costpacked.tex, the comparison cost for changing the
side of an incoming readout. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real

/-- Squared triangle inequality for the Hilbert–Schmidt norm (sec:packed). -/
lemma triangle (X Y : Matrix κ ι ℂ) :
    sqF (X+Y) ≤ (√(sqF X)+√(sqF Y))^2 := by
  rw [plus,add_sq,sq_sqrt (sqF_nn _),sq_sqrt (sqF_nn _)]
  linarith only [dot_bound X Y]

/-- Pay for a matrix by a comparison matrix and their difference (sec:packed). -/
lemma pay_diff (X Y : Matrix κ ι ℂ) :
    sqF X ≤ (√(sqF Y)+√(sqF (Y-X)))^2 := by
  rw [diff Y X,dot_sym Y,add_comm (sqF Y),← diff X Y]
  simpa only [add_comm Y,sub_add_cancel] using triangle Y (X-Y)

variable {A Z : Type} [Fintype A] [Fintype Z]

/-- Triangle inequality after summing over labels and averaging over draws (sec:packed). -/
lemma stack_triangle (p : Draw Z) {f g h : Z → A → ℝ}
    (hf : ∀ z i, 0 ≤ f z i) (hg : ∀ z i, 0 ≤ g z i)
    (hu : ∀ z i, h z i ≤ (√(f z i)+√(g z i))^2) :
    √(p.E (fun z => ∑ i, h z i)) ≤
      √(p.E (fun z => ∑ i, f z i))+√(p.E (fun z => ∑ i, g z i)) := by
  apply p.triangle (fun z => sum_nonneg fun i _ => hf z i)
    (fun z => sum_nonneg fun i _ => hg z i)
  intro z
  exact (sqrt_le_iff.mp (sum_triangle (hf z) (hg z) (hu z))).2

variable [DecidableEq ι] [DecidableEq κ]
  (D : Projectors A κ) (C : Projectors A ι) (Y : Matrix κ ι ℂ)

/-- The cross pairing of opposite projections is their matching energy (sec:packed). -/
lemma read_product (a : A) :
    dot (D.E a*Y) (Y*C.E a) = sqF (D.E a*Y*C.E a) := by
  rw [dot,square_right (orth C a),cycle]
  simp only [conjTranspose_mul,BridgePath.proj_star,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Yᴴ (D.E a) (D.E a),D.proj]

/-- The sum of squared readout discrepancies equals twice the disagreement mass (sec:packed). -/
theorem read_difference :
    ∑ a, sqF (D.E a*Y-Y*C.E a) = 2*wrong D C Y := by
  simp only [diff,read_product,sum_sub_distrib,sum_add_distrib,← Finset.mul_sum,
    resolve_l,resolve_r,wrong]
  ring

/-- Move the incoming readout across the state at the cost of twice the mismatch under the root
(sec:packed). -/
theorem incoming_change (R : A → Op ι) (hr : ∀ a, Orth (R a)) :
    √(∑ a, sqF (Y*C.E a*R a)) ≤ √(∑ a, sqF (D.E a*Y*R a))+√(2*wrong D C Y) := by
  rw [← read_difference]
  refine sum_triangle (fun a => sqF_nn _) (fun a => sqF_nn _) ?_
  intro a
  have h := pay_diff (Y*C.E a*R a) (D.E a*Y*R a)
  rw [← Matrix.sub_mul] at h
  refine h.trans ?_
  gcongr
  exact proj_right (hr a) _

#print axioms stack_triangle
#print axioms read_difference
#print axioms incoming_change
end MIPStar.GapFormal.HS
