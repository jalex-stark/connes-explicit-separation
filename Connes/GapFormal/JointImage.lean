import Connes.GapFormal.OutsideError

/-! Dinur/paper/costmoving.tex. Pointwise identities on the four
orthogonal blocks of two commuting projections. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1000000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} (L : Family p ι) (R : Family q ι)

/-- Sum of the two squared changes at a single pair of questions (sec:moving). -/
def whole (x : X) (y : Y) (z : ι → ℂ) :=
  N₂ (z-L.U x) + N₂ (z-R.U y)

/-- Joint cut for two opposite prompts (sec:moving). -/
def joint (x : X) (y : Y) := L.P x*R.P y

/-- Sum of the two displacement energies inside the joint image (sec:moving). -/
def inside (x : X) (y : Y) (z : ι → ℂ) :=
  N₂ (joint L R x y *ᵥ (z-L.U x)) + N₂ (joint L R x y *ᵥ (z-R.U y))

/-- Squared norm with the projected component weighted by t (sec:moving). -/
def weight (t : ℝ) (P : Op ι) (v : ι → ℂ) := N₂ v + (t-1)*N₂ (P *ᵥ v)

variable {L R} {x : X} {y : Y} {z : ι → ℂ}

/-- Bound a squared norm by two comparison energies and their cross term (sec:moving). -/
lemma change_identity (a b C : ι → ℂ) :
    N₂ C ≤ N₂ a+N₂ b + 2*ip (C-a) (C-b) := by
  have h := sq_nonnegative (C-(a+b))
  rw [sq_sub,sq_plus,ip_add_r] at h
  rw [ip_sub_l,ip_sub_r,ip_sub_r,ip_self,ip_sym a C]
  linarith only [h]

namespace Opposite
variable (h : Opposite L R)
include h

/-- The two opposite projections have an orthogonal product (sec:moving). -/
lemma orth (x : X) (y : Y) : Orth (joint L R x y) :=
  (L.orth x).joint (R.orth y) (h x y)

/-- The left vector already lies in its own range (sec:moving). -/
lemma left (x : X) (y : Y) :
    joint L R x y *ᵥ L.U x = R.P y *ᵥ L.U x := by
  rw [joint,h x y,← mulVec_mulVec,L.fixed]

/-- The energy lost at the joint cut is the sum of the opposite leakages (sec:moving). -/
lemma exterior_eq (hz : joint L R x y *ᵥ z = z) :
    whole L R x y z - inside L R x y z =
      N₂ (R.outside (L.U x) y) + N₂ (L.outside (R.U y) x) := by
  have hr : joint L R x y *ᵥ R.U y = L.P x *ᵥ R.U y := by
    rw [joint,← mulVec_mulVec,R.fixed]
  have e (a : ι → ℂ) :
      N₂ (z-a)-N₂ (joint L R x y *ᵥ (z-a)) = N₂ (a-joint L R x y *ᵥ a) := by
    rw [← (h.orth x y).complement,mulVec_sub,hz,show z-a-(z-joint L R x y *ᵥ a) =
      -(a-joint L R x y *ᵥ a) by abel]
    simp only [← ip_self,ip,star_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  unfold whole inside
  rw [add_sub_add_comm,e,e,h.left,hr]
  rfl

/-- The projected cross term is the pairing of the two local residuals (sec:moving). -/
lemma residual_cross (x : X) (y : Y) (C : ι → ℂ) :
    ip (joint L R x y *ᵥ (L.U x-C)) (joint L R x y *ᵥ (R.U y-C)) =
      ip (L.residual C x) (R.residual C y) := by
  have hu : L.P x *ᵥ L.residual C x = L.residual C x := by
    simp only [Family.residual,Family.applied,mulVec_sub,L.fixed,(L.orth x).applied]
  have hv : R.P y *ᵥ R.residual C y = R.residual C y := by
    simp only [Family.residual,Family.applied,mulVec_sub,R.fixed,(R.orth y).applied]
  rw [← (L.orth x).cross (R.orth y) _ _ (h x y) hu hv]
  have h₁ : L.P x*R.P y*L.P x = L.P x*R.P y := by
    rw [Matrix.mul_assoc,← h x y,← Matrix.mul_assoc,(L.orth x).sq]
  simp only [joint,Family.residual,Family.applied,mulVec_sub,mulVec_mulVec,h₁,
    Matrix.mul_assoc (L.P x) (R.P y) (R.P y),(R.orth y).sq]

/-- Bound one weighted displacement by local errors and the two projected means (sec:moving). -/
theorem pointwise (hz : joint L R x y *ᵥ z = z) (C : ι → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    weight t (joint L R x y) (z-C) ≤
      t*inside L R x y z + 2*t*ip (L.residual C x) (R.residual C y) +
        (N₂ C-ip (L.applied C x) (R.applied C y)) := by
  let P := joint L R x y
  have hP := h.orth x y
  have h₀ : N₂ (P *ᵥ C) = ip (L.applied C x) (R.applied C y) := by
    unfold Family.applied
    rw [hP.energy,ip_adj,(L.orth x).star,mulVec_mulVec]
    rfl
  have he : N₂ (z-C) - N₂ (P *ᵥ (z-C)) = N₂ C-N₂ (P *ᵥ C) := by
    rw [mulVec_sub,hz,sq_sub,sq_sub,hP.reduce _ _ hz]
    ring
  have u := change_identity (P *ᵥ (z-L.U x)) (P *ᵥ (z-R.U y)) (P *ᵥ (z-C))
  rw [← mulVec_sub,← mulVec_sub,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,
    h.residual_cross] at u
  change N₂ (z-C)+(t-1)*N₂ (P *ᵥ (z-C)) ≤ _
  unfold inside
  linarith only [he,h₀,mul_le_mul_of_nonneg_left u ht]

#print axioms exterior_eq
#print axioms pointwise
end Opposite
end MIPStar.GapFormal.Moving
