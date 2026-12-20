import Connes.GapFormal.PinchLoss

/-! Dinur/paper/costcoherent.tex eq:off. For a rectangular input,
Cauchy on the two sandwiched projections gives the commutator bound
after summing over the readout. No singular-basis extension is needed. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {A P : Type} [Fintype A] [Fintype P] [DecidableEq ι] [DecidableEq κ]
  (D : Projectors A κ) (C : Projectors A ι) (Y : Matrix κ ι ℂ)

/-- Mass on unequal compared summaries (eq:off). -/
def wrong := sqF Y - ∑ a, sqF (D.E a*Y*C.E a)

/-- The mismatched outcome mass is nonnegative (eq:off). -/
lemma wrong_nn : 0 ≤ wrong D C Y := by
  apply sub_nonneg.mpr
  refine (sum_le_sum fun a _ => proj_right (orth C a) (D.E a*Y)).trans_eq ?_
  exact resolve_l D Y

namespace Polar
variable {Y} (p : Polar Y)

omit [DecidableEq κ] in
/-- Exchange the two factors in the sandwiched projection's squared norm (eq:off). -/
lemma second_sq {L : Op ι} (hl : Orth L) :
    sqF (sandwich p.pos L) = sqF (L*p.X*L) := by
  rw [sand_sq p.pos hl.star,square_right hl,conjTranspose_mul,hl.star,p.star]
  rw [rotate _ (p.X*L)]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc p.X L L,hl.sq]

/-- Represent the matching energy by a sandwiched pairing (eq:off). -/
theorem cross_match (a : A) :
    sqF (D.E a*Y*C.E a) =
      dot (p.first (D.E a)) (sandwich p.pos (C.E a)) := by
  rw [← p.pairing (orth D a),square_right (orth C a),cycle]

/-- The omitted mass is at most twice the physical mismatch mass (eq:off). -/
theorem coarse_control : sqF (off C p.X) ≤ 2*wrong D C Y := by
  have h (a : A) : 2*sqF (D.E a*Y*C.E a) ≤
      sqF (p.first (D.E a))+sqF (C.E a*p.X*C.E a) := by
    have e := sqF_nn (p.first (D.E a) - sandwich p.pos (C.E a))
    rw [diff,p.second_sq (orth C a),← p.cross_match D C] at e
    exact sub_nonneg.mp e
  have he := sum_le_sum (s:=univ) fun a _ => h a
  rw [sum_add_distrib,← Finset.mul_sum,← diag_sum] at he
  rw [off_sq,p.square,wrong]
  linarith only [he,p.full_cost D]

end Polar

variable {Z : Type} [Fintype Z] [DecidableEq P] [DecidableEq A]
  {μ : Draw Z} {f : Z → P → A} {χ : ℝ}

/-- Grouping varies with the public seed. Use any upper bound on the collision probability, so
the joint label can include extra fields (eq:off). -/
theorem Collision.controls (C : Projectors P ι) (D : Z → Projectors A κ)
    (e : Collision μ f χ) (hc : 0 ≤ χ) :
    (1-χ)*sqF (off C (polar Y).X) ≤
      2*μ.E (fun z => wrong (D z) (coarse C (f z)) Y) := by
  let X := (polar Y).X
  have h := μ.mono fun z => (polar Y).coarse_control (D z) (coarse C (f z))
  rw [μ.scale] at h
  have h₁ := e.omitted C (off C X) hc
  rw [off_id] at h₁
  have h₂ := μ.cong fun z => nested_loss C (f z) X
  rw [μ.add,μ.const] at h₂
  unfold X at *
  linarith only [h,h₁,h₂]

#print axioms wrong_nn
#print axioms Polar.coarse_control
#print axioms Collision.controls
end MIPStar.GapFormal.HS
