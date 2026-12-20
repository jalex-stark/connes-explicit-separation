import Connes.GapFormal.StageCharge

/-! Dinur/paper/costdirect.tex eq:Efull. Pointwise information budget and
its transfer to a stage, conditioned on everything visible in the prefix. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real ScalePrice
variable {A Z : Type} [Fintype A] [Fintype Z] [DecidableEq ι] [DecidableEq κ]

/-- The pointwise charges supplied by a physical prefix comparison (eq:Efull). -/
structure HandOff (D : Projectors A κ) (C : Projectors A ι)
    (Y V : Matrix κ ι ℂ) (T x : ℝ) : Prop where
  forward : ∃ Q : Op κ, Orth Q ∧ (∀ a, D.E a*Q = Q*D.E a) ∧
    sqF (V-aligned D C (Q*Y)) ≤ T*x
  loss : wrong D C Y ≤ T*x
  shift : sqF (V-Y) ≤ 1256/1000*x

omit [DecidableEq ι] in
/-- Frame energy is a sum of nonnegative terms (eq:Efull). -/
lemma frame_nn (D : Projectors A κ) (Y : Matrix κ ι ℂ) (R : A → Op ι) :
    0 ≤ frame D Y R := sum_nonneg fun _ _ => sqF_nn _

variable (μ : Draw Z) {D : Z → Projectors A κ} {C : Z → Projectors A ι}
  {Y : Matrix κ ι ℂ} {V : Z → Matrix κ ι ℂ} {T : ℝ} {x : Z → ℝ}
  (h : ∀ z, HandOff (D z) (C z) Y (V z) T (x z))
include h

/-- Transfer a frame measurement to the aligned matrix with its first displacement cost
(eq:Efull). -/
theorem HandOff.front {R : Z → A → Op ι} (hr : ∀ z a, Orth (R z a)) :
    √(μ.E fun z => frame (D z) (V z) (R z)) ≤
    √(μ.E fun z => ∑ a, sqF ((D z).E a*Y*(C z).E a*R z a))+√(T*μ.E x) := by
  rw [← μ.scale]
  refine μ.lift_add ?_ (fun z => sum_nonneg fun a _ => sqF_nn _)
    (fun z => (wrong_nn _ _ _).trans (h z).loss)
  intro z
  obtain ⟨Q,hq,hc,he⟩ := (h z).forward
  exact (forward_frame (D z) (C z) Y (hr z) (V z) hq hc).trans
    (add_le_add_right (sqrt_le_sqrt he) _)

/-- Return to the incoming readout using the separation allowance (eq:Efull). -/
theorem HandOff.back {U : Z → A → Op ι} (hu : ∀ z a, Orth (U z a)) :
    √(prior Y D μ U) ≤
    √(μ.E fun z => frame (D z) (V z) (U z))+√(1256/1000*μ.E x) := by
  rw [← μ.scale]
  refine μ.lift_add ?_ (fun z => frame_nn _ _ _) (fun z => (sqF_nn _).trans (h z).shift)
  intro z
  exact (frame_lip (D z) Y (hu z) (V z)).trans
    (add_le_add_right (sqrt_le_sqrt (h z).shift) _)

/-- Combine both changes with the packed root estimate for a single stage (eq:Efull). -/
theorem HandOff.cost {R U : Z → A → Op ι} (hr : ∀ z a, Orth (R z a))
    (hu : ∀ z a, Orth (U z a)) (ht : 0 ≤ T)
    (he : √(μ.E fun z => ∑ a, sqF ((D z).E a*Y*(C z).E a*R z a)) ≤
      √W.rootError*√(prior Y D μ U)+W.packed*√(μ.E fun z => wrong (D z) (C z) Y)) :
    √(μ.E fun z => frame (D z) (V z) (R z)) ≤
      W.stageFee T*√(μ.E x)+√W.rootError*√(μ.E fun z => frame (D z) (V z) (U z)) := by
  refine W.stage_cost ht (HandOff.front μ h hr) he (HandOff.back μ h hu) ?_
  rw [← μ.scale]
  exact μ.mono fun z => (h z).loss

#print axioms HandOff.front
#print axioms HandOff.back
#print axioms HandOff.cost
end MIPStar.GapFormal.HS
