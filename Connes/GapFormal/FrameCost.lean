import Connes.GapFormal.Claims

/-! Dinur/paper/costcoherent.tex eq:shortprefix. In the forward
transfer keep the full projection. Drop its commuting image cut at
the end. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real BridgePath
variable {A : Type} [Fintype A] [DecidableEq ι] [DecidableEq κ]
  (D : Projectors A κ) (C : Projectors A ι) (Y : Matrix κ ι ℂ)

/-- Successful readout cost for each claim of the full measurement (eq:shortprefix). -/
def frame (R : A → Op ι) := ∑ a, sqF (D.E a*Y*R a)

/-- Matching part of a full/prefix comparison on a rectangular vector (eq:shortprefix). -/
def aligned := ∑ a, D.E a*Y*C.E a

/-- A left readout of the aligned matrix selects the matching block (eq:shortprefix). -/
lemma aligned_at (a : A) :
    D.E a*aligned D C Y = D.E a*Y*C.E a := by
  rw [aligned,Matrix.mul_sum,sum_eq_single a]
  · simp only [← Matrix.mul_assoc,D.proj]
  · intro b _ hb
    simp only [← Matrix.mul_assoc,proj_orthogonal D _ _ (Ne.symm hb),Matrix.zero_mul]
  · simp

/-- The alignment error is exactly the disagreement mass (eq:shortprefix). -/
theorem aligned_loss : sqF (Y-aligned D C Y) = wrong D C Y := by
  rw [← resolve_l D (Y-aligned D C Y)]
  have h (a) : dot (D.E a*Y) (D.E a*Y*C.E a) = sqF (D.E a*Y*C.E a) := by
    rw [dot,square_right (orth C a),cycle,← Matrix.mul_assoc]
  simp only [Matrix.mul_sub,aligned_at,diff,h,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,resolve_l,wrong]
  ring

variable {R : A → Op ι} (hr : ∀ a, Orth (R a))
include hr

/-- Changing the state moves the frame norm by at most the Hilbert–Schmidt distance
(eq:shortprefix). -/
theorem frame_lip (V : Matrix κ ι ℂ) :
    √(frame D Y R) ≤ √(frame D V R)+√(sqF (V-Y)) := by
  rw [← resolve_l D (V-Y)]
  unfold frame
  refine sum_triangle (fun a => sqF_nn _) (fun a => sqF_nn _) ?_
  intro a
  have e := pay_diff (D.E a*Y*R a) (D.E a*V*R a)
  rw [← Matrix.sub_mul,← Matrix.mul_sub] at e
  refine e.trans ?_
  gcongr
  exact proj_right (hr _) _

/-- Transfer the frame estimate through the full projection and the alignment correction
(eq:shortprefix). -/
theorem forward_frame (V : Matrix κ ι ℂ) {Q : Op κ} (hq : Orth Q)
    (hc : ∀ a, D.E a*Q = Q*D.E a) :
    √(frame D V R) ≤
    √(∑ a, sqF (D.E a*Y*C.E a*R a))+√(sqF (V-aligned D C (Q*Y))) := by
  have e := frame_lip D V hr (aligned D C (Q*Y))
  rw [diff,dot_sym,add_comm (sqF (aligned D C (Q*Y))),← diff] at e
  refine e.trans (add_le_add_left (sqrt_le_sqrt ?_) _)
  refine sum_le_sum fun a _ => ?_
  rw [aligned_at,← Matrix.mul_assoc,hc]
  simp only [Matrix.mul_assoc]
  exact proj_left hq _

#print axioms aligned_loss
#print axioms frame_lip
#print axioms forward_frame
end MIPStar.GapFormal.HS
