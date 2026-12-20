import Connes.GapFormal.ExteriorVariance

/-! Dinur/paper/costweighted.tex eq:tilt, the improved exterior square.
The shift σ and correlation s can now differ. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {p : Draw X} {q : Draw Y} {μ : Draw (X × Y)} {s σ t k c : ℝ}
  {L : Family p ι} {R : Family q ι}

/-- Split the reflected error between the two quadratic charges (eq:tilt). -/
private lemma reflect_cost {u v x y A B : ℝ} (hs : 0 < s) (hr : 0 < σ)
    (h₁ : x ≤ 4*u) (h₂ : y ≤ v)
    (h : 2*|A-B| ≤ s*(s/(2*σ)*x+(s/(2*σ))⁻¹*y)) :
    B ≤ A+s^2/σ*u+σ*v := by
  have he : s*(s/(2*σ)*x+(s/(2*σ))⁻¹*y) ≤
      s*(s/(2*σ)*(4*u)+(s/(2*σ))⁻¹*v) :=
    mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by positivity))) hs.le
  have ht : s*(s/(2*σ)*(4*u)+(s/(2*σ))⁻¹*v) = 2*(s^2/σ*u+σ*v) := by
    field_simp
    ring
  linarith only [h.trans (he.trans_eq ht),neg_le_abs (A-B)]

/-- Use reflection to bound exterior leakage with a variance penalty scaled by squared
correlation (eq:tilt). -/
lemma Opposite.reflect (h : Opposite L R) (w : Coupled p q μ s) (hs : 0 < s)
    (hr : 0 < σ) (a : ι → ℂ) (ha : L.M *ᵥ a + σ • a = p.mean L.U) :
    ip (p.mean L.U) (a-R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + s^2/σ*var p L.U := by
  have e : μ.E (fun z => ip (L.reflected a z.1) (R.outside a z.2)) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) := by
    apply μ.mono
    intro z
    rw [Family.reflected,ip_sub_l,ip_smul_l]
    exact h.lower ..
  have g := w.corr (L.reflected a) (R.outside a) (by positivity : 0 < s/(2*σ))
  have hv : var q (R.outside a) ≤ ip a (a-R.M *ᵥ a) := by
    rw [R.var_outside]
    exact R.var_applied_le a
  have b := reflect_cost hs hr (L.reflected_variance a hr.le ha) hv g
  rw [L.mean_reflected,R.mean_outside,ip_sub_l,ip_smul_l] at b
  have he : ip (p.mean L.U) (a-R.M *ᵥ a) =
      ip (L.M *ᵥ a) (a-R.M *ᵥ a)+σ*ip a (a-R.M *ᵥ a) := by
    rw [← ha,ip_add_l,ip_smul_l]
  linarith only [b,he,e]

/-- The regularizer absorbs the variance charge of the opposite side (eq:tilt). -/
theorem Opposite.tilt_leakage [DecidableEq ι] (h : Opposite L R)
    (w : Coupled p q μ s) (hs : 0 < s) (hr : 0 < σ) (a : ι → ℂ)
    (ha : smooth σ L.M *ᵥ a = p.mean L.U) :
    ip (p.mean L.U) (a-smooth σ R.M *ᵥ a) ≤
      μ.E (fun z => N₂ (R.outside (L.U z.1) z.2)) + s^2/σ*var p L.U := by
  rw [smooth_gap _ hr.le]
  rw [resolve] at ha
  exact h.reflect w hs hr _ ha

#print axioms Opposite.reflect
#print axioms Opposite.tilt_leakage
end MIPStar.GapFormal.Moving
