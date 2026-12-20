import Connes.GapFormal.ApplyMotion
import Connes.Dinur.BridgeWalsh.Cell

/-! Dinur/paper/costprices.tex, eq:Hlocal. A two-price transfer for any
event measurable on the local answers, with only the projected cross term. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1000000

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- Cost on changing the vector. The displacement itself need not be in the image. The original
event vector is in the image by commutation (eq:Hlocal). -/
theorem projected_event {R J : Op ι} (hr : Orth R) (hj : Orth J)
    (he : R*J = J*R) {z : ι → ℂ} (hz : R *ᵥ z = z) {t : ℝ} (ht : 1 < t)
    (C : ι → ℂ) : N₂ (J *ᵥ C) ≤ (1+1/(t-1))*N₂ (J *ᵥ z)+weight t R (z-C) := by
  have h₀ : R *ᵥ (J *ᵥ z) = J *ᵥ z := by rw [mulVec_mulVec,he,← mulVec_mulVec,hz]
  have h₁ := ip_young (J *ᵥ z) (J *ᵥ (R *ᵥ (z-C))) (-(t-1))
  rw [mulVec_mulVec,← he,← mulVec_mulVec,hr.reduce _ _ h₀] at h₁
  have h₂ := hj.contract (z-C)
  have h₃ := hj.contract (R *ᵥ (z-C))
  rw [mulVec_mulVec,← he,← mulVec_mulVec] at h₃
  have h₄ : (1+1/(t-1))*(t-1) = t := by
    rw [add_mul,one_mul,div_mul_cancel₀ _ (sub_pos.mpr ht).ne',sub_add_cancel]
  have heq : N₂ (J *ᵥ C) = N₂ (J *ᵥ z)+N₂ (J *ᵥ (z-C)) -
      2*ip (J *ᵥ z) (J *ᵥ (z-C)) := by rw [← sq_sub,mulVec_sub,sub_sub_cancel]
  rw [heq,weight]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (sub_pos.mpr ht).le,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (t-1)),
    congrArg (fun r => r*N₂ (J *ᵥ z)) h₄]

variable [DecidableEq ι] [DecidableEq κ] (P : Lens A ι) (Q : Lens B κ) (bad : A → B → Bool)

/-- Joint projection of the losing event in a projective measurement (eq:Hlocal). -/
def losing : Op (ι × κ) :=
  select (BridgeWalsh.product P.toProjectors Q.toProjectors) (fun i => bad i.1 i.2)

/-- Summing the rejecting outcomes gives an orthogonal projection (eq:Hlocal). -/
lemma losing_orth : Orth (losing P Q bad) := ⟨select_star ..,select_proj ..⟩

/-- The rejection projection commutes with the joint cut (eq:Hlocal). -/
lemma losing_comm :
    (P.cut ⊗ₖ Q.cut)*losing P Q bad = losing P Q bad*(P.cut ⊗ₖ Q.cut) := by
  unfold losing select
  rw [Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split
  · simp only [BridgeWalsh.product,← mul_kronecker_mul,P.commute,Q.commute]
  · rw [Matrix.mul_zero,Matrix.zero_mul]

/-- Projected energy is exactly the rejection probability on the given vector (eq:Hlocal). -/
lemma losing_eq (u : ι × κ → ℂ) :
    N₂ (losing P Q bad *ᵥ u) = event u P.toProjectors Q.toProjectors bad := by
  rw [(losing_orth P Q bad).energy]
  simp only [ip,losing,select,Fintype.sum_prod_type,event,sum_mulVec,dotProduct_sum,
    Complex.re_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by split; rfl; simp

variable {X Y J : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {G : Game X Y A B} {price : J → Penalty} (S : Exposure G price ι κ)

/-- Rejection mass on a common vector, before averaging (eq:Hlocal). -/
def rejectAt (C : ι × κ → ℂ) (x : X) (y : Y) :=
  event C (S.P x).toProjectors (S.Q y).toProjectors (reject G x y)

/-- Transfer rejection to the center by paying the weighted vector displacement (eq:Hlocal). -/
theorem loss_change (x : X) (y : Y) {t : ℝ} (ht : 1 < t) (C : ι × κ → ℂ) :
    rejectAt S C x y ≤ (1+1/(t-1))*Signal.loss S x y +
      weight t (S.both x y) (S.z x y-C) := by
  have h := projected_event (S.orth x y)
    (losing_orth (S.P x) (S.Q y) (reject G x y)) (losing_comm ..) (S.fix_z x y) ht C
  simpa only [losing_eq] using h

#print axioms projected_event
#print axioms loss_change
end MIPStar.GapFormal.Moving
