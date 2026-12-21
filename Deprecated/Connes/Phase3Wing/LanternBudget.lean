import Connes.Phase3Wing.LanternBudget
import Deprecated.Connes.Phase3Wing.LanternTurn

/-! Declarations formerly in `Connes.Phase3Wing.LanternBudget` that no main theorem uses. -/

/-! The peak, active, translating and separating columns may overlap,
except that neither translation nor separation uses the active column. -/
namespace MIPStar.Connes.Phase3Wing.Lantern
open Square Matrix AltPort Phase3Small Finset
open Wide (lo hi)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C α β δ : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

theorem combine {y n u : ℝ} (h : y ≤ n*α) (hd : 0 ≤ δ)
    (split : α^2 + β^2 ≤ δ^2) (hu : 0 ≤ u) (w : (2001/1000*n)^2 + (41/10)^2 ≤ (u*(83/100))^2) :
    2001/1000*y + 41/10*β ≤ u*(83/100*δ) := by
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2001/1000)) _).trans
  have k := (mul_le_mul_of_nonneg_left split (show 0 ≤ (2001/1000*n)^2 + (41/10)^2 by positivity)).trans
    (mul_le_mul_of_nonneg_right w (sq_nonneg δ))
  have z := sq_nonneg (2001/1000*n*β-41/10*α)
  nlinarith only [k,z,show 0 ≤ u*(83/100*δ) by positivity]

theorem bound {a b c d e f N : ℕ} {y : ℝ} (u : ℕ)
    (q : Limit a b c d e f N) (x j : J) (b₀ : I)
    (h : y*1000 ≤ coeff r a b c d e f x j (index j b₀) (sep (lo j b₀) (hi j b₀)))
    (ha : 0 ≤ α) (g₀ : energy r.ρ ≤ 4*α^2) (hd : 0 ≤ δ) (sp : α^2 + β^2 ≤ δ^2)
    (w : (2001/1000*((N:ℝ)/1000))^2 + (41/10)^2 ≤ ((u:ℝ)*(83/100))^2) :
    2001/1000*y + 41/10*β ≤ (u:ℝ)*(83/100*δ) := by
  have v := h.trans (estimate r q x j _ _ (index_ne j b₀) (sep_ne j b₀) ha g₀)
  exact combine (by linarith only [v]) hd sp (by positivity) w

end
end MIPStar.Connes.Phase3Wing.Lantern
