import Connes.GapFormal.Family

/-! Dinur/paper/costmoving.tex, shifted inverses. Bound their inner
products by completing squares against the supported question vector. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
open scoped MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000

variable {X ι : Type} [Fintype X] [Fintype ι] {s : ℝ}

/-- Fraction of the complement added in regularizing the operator (sec:moving). -/
def coefficient (s : ℝ) := (1+s)⁻¹*s

/-- The smoothing fraction lies between zero and its shift parameter (sec:moving). -/
lemma coeff_bounds (hs : 0 ≤ s) : 0 ≤ coefficient s ∧ coefficient s ≤ s := by
  unfold coefficient
  have h : 0 < 1+s := by positivity
  exact ⟨by positivity,mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (by linarith))⟩

variable [DecidableEq ι]

/-- Separate the smoothed action into the original and complementary actions (sec:moving). -/
lemma smooth_action (P : Op ι) (hs : 0 ≤ s) (x : ι → ℂ) :
    smooth s P *ᵥ x = P *ᵥ x + coefficient s • (x-P *ᵥ x) := by
  have e : (1+s)⁻¹ = 1-coefficient s := by
    unfold coefficient
    have hn : 0 < 1+s := by positivity
    field_simp
    ring
  rw [smooth,smul_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_add,smul_smul,e,
    sub_smul,one_smul,smul_sub]
  rw [← e]
  change _ + coefficient s • x = _
  abel

/-- Express the remaining gap after smoothing as a scaled complement (sec:moving). -/
lemma smooth_gap (P : Op ι) (hs : 0 ≤ s) (x : ι → ℂ) :
    x-smooth s P *ᵥ x = (1+s)⁻¹ • x-P *ᵥ ((1+s)⁻¹ • x) := by
  have e : 1-coefficient s = (1+s)⁻¹ := by
    unfold coefficient
    have hn : 0 < 1+s := by positivity
    field_simp
    ring
  rw [smooth_action _ hs,Matrix.mulVec_smul,← smul_sub,← e,sub_smul,one_smul]
  abel

/-- Write smoothing as the normalized sum of the original operator and a scalar shift
(sec:moving). -/
lemma resolve (P : Op ι) (s : ℝ) (x : ι → ℂ) :
    smooth s P *ᵥ x = P *ᵥ ((1+s)⁻¹ • x) + s • ((1+s)⁻¹ • x) := by
  rw [smooth,smul_mulVec,add_mulVec,smul_mulVec,one_mulVec,smul_add,
    Matrix.mulVec_smul,smul_comm s]

namespace Family
variable {p : Draw X} (L : Family p ι) {a : ι → ℂ}

/-- Bound the pairing with a resolved mean by the raw second moment (sec:moving). -/
lemma support (hs : 0 ≤ s) (h : smooth s L.M *ᵥ a = p.mean L.U) :
    ip (p.mean L.U) a ≤ p.E (fun x => N₂ (L.U x)) := by
  have he := L.external_le a
  rw [Draw.spread_eq,ip_sub_r,ip_self] at he
  have hf : ip a (p.mean L.U) = ip a (L.M *ᵥ a) +
      coefficient s * ip a (a-L.M *ᵥ a) := by
    rw [← h,smooth_action _ hs,ip_add_r,ip_smul_r]
  rw [ip_sym a (p.mean L.U)] at hf
  linarith only [he,hf,mul_nonneg (coeff_bounds hs).1 (L.outside_nn a)]

omit [DecidableEq ι] in
/-- Resolving the mean produces projected copies with no greater variance (sec:moving). -/
lemma variance_resolved (hs : 0 ≤ s) (he : L.M *ᵥ a+s • a = p.mean L.U) :
    var p (L.applied a) ≤ var p L.U := by
  have h := var_nn p (L.residual a)
  have h₁ := L.spread_eq a
  rw [var,L.mean_residual] at h
  rw [Draw.spread_eq] at h₁
  rw [L.var_applied,var]
  rw [← he,sq_sub] at h
  rw [← he,ip_add_l,ip_smul_l,ip_self] at h₁
  rw [ip_add_l,ip_smul_l,ip_self] at h
  have z := mul_nonneg hs (L.outside_nn a)
  rw [ip_sub_r,ip_self] at z h₁
  rw [← he]
  rw [ip_sym (L.M *ᵥ a) a] at h₁
  linarith only [z,h,h₁]

/-- The spread controls the squared displacement induced by regularization (sec:moving). -/
lemma movement (hs : 0 ≤ s) (v : ι → ℂ) :
    N₂ (smooth s L.M *ᵥ v-L.M *ᵥ v) ≤ s^2 * p.spread L.U v := by
  rw [smooth_action _ hs,add_sub_cancel_left,sq_scale]
  exact mul_le_mul (pow_le_pow_left₀ (coeff_bounds hs).1 (coeff_bounds hs).2 2)
    ((L.jensen_outside v).trans (L.external_le v)) (sq_nonnegative _) (sq_nonneg _)

#print axioms support
#print axioms variance_resolved
#print axioms movement
end Family
end MIPStar.GapFormal.Moving
