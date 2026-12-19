import Connes.Phase3Wing.LanternLimits
import Connes.Phase3Wing.RaySite

namespace MIPStar.Connes.Phase3Wing.Ray
open Lantern
open Square Matrix AltPort Phase3Small Finset
open Wide (lo hi)
open Duo (Site)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C α β δ : ℝ} {g : Snap T ε}
    (r : Gauge g A B C) (p : Sector.Peak r.ρ)

theorem combine {y n u : ℝ} (h : y ≤ n*α) (hd : 0 ≤ δ)
    (split : α^2 + β^2 ≤ δ^2) (hu : 0 ≤ u) (w : (2001/1000*n)^2 + (41/10)^2 ≤ (u*(72/100))^2) :
    2001/1000*y + 41/10*β ≤ u*(72/100*δ) := by
  apply (add_le_add_left (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2001/1000)) _).trans
  have k := (mul_le_mul_of_nonneg_left split (show 0 ≤ (2001/1000*n)^2 + (41/10)^2 by positivity)).trans
    (mul_le_mul_of_nonneg_right w (sq_nonneg δ))
  have z := sq_nonneg (2001/1000*n*β-41/10*α)
  nlinarith only [k,z,show 0 ≤ u*(72/100*δ) by positivity]

theorem bound {a b c d e f N : ℕ} {y : ℝ} (u : ℕ)
    (q : Limit a b c d e f N) (x j : J) (b₀ : I)
    (h : y*1000 ≤ coeff r a b c d e f x j (index j b₀) (sep (lo j b₀) (hi j b₀)))
    (ha : 0 ≤ α) (g₀ : energy r.ρ ≤ 4*α^2) (hd : 0 ≤ δ) (sp : α^2 + β^2 ≤ δ^2)
    (w : (2001/1000*((N:ℝ)/1000))^2 + (41/10)^2 ≤ ((u:ℝ)*(72/100))^2) :
    2001/1000*y + 41/10*β ≤ (u:ℝ)*(72/100*δ) := by
  have v := h.trans (estimate r q x j _ _ (index_ne j b₀) (sep_ne j b₀) ha g₀)
  exact combine (by linarith only [v]) hd sp (by positivity) w

theorem early_limit : Limit 3000 0 0 3415 1000 1000 11365 := by
  unfold Limit
  decide +kernel

theorem reduced_limit : Limit 5733 500 250 6245 2000 2000 22423 := by
  unfold Limit
  decide +kernel

theorem bill (ha : 0 ≤ α) (h : energy r.ρ ≤ 4*α^2) (hd : 0 ≤ δ)
    (sp : α^2 + β^2 ≤ δ^2) (u v : Site) :
    2001/1000*price r p u.1 v.1 u.2 v.2 + 41/10*β ≤ (Beam.units u v : ℝ)*(72/100*δ) := by
  rcases u with ⟨x,a⟩
  rcases v with ⟨j,b⟩
  simp only [price,Beam.units,Orbit.units]
  by_cases c : x=0
  · subst x
    by_cases t : lo j b = 0 ∧ a = 0
    · simp only [if_true,if_pos t,if_pos t.1,if_pos t.2]
      refine bound r 17 prep_limit p.x j b ?_ ha h hd sp (by norm_num)
      norm_num [coeff,prep,lane]
      linarith
    have eq : (if lo j b = 0 then if a = 0 then 17 else 33 else 33 : ℕ) = 33 := by
      split_ifs <;> simp_all
    simp only [if_true,if_neg t,eq]
    refine bound r 33 early_limit p.x j b ?_ ha h hd sp (by norm_num)
    norm_num [coeff,early,short,remFee,lane]
    linarith
  simp only [if_neg c]
  by_cases e : lo j b = 0
  · simp only [if_pos e]
    refine bound r 52 close_limit p.x j b ?_ ha h hd sp (by norm_num)
    norm_num [coeff,closeFee,prep,lane,aliceFee]
    linarith only [tip_pos r p.x,top_pos r,center_pos r]
  simp only [if_neg e]
  rcases (by decide : ∀ x : J, x ≠ 0 → x=1 ∨ x=2) x c with rfl|rfl
  · rw [if_pos (Or.inl rfl),if_pos rfl]
    refine bound r 66 reduced_limit p.x j b ?_ ha h hd sp (by norm_num)
    norm_num [coeff,middleFee,narrow,remFee,lane,aliceFee]
    linarith
  rw [if_neg (not_or.mpr ⟨by decide,e⟩),if_neg (by decide : (2:J) ≠ 1)]
  refine bound r 88 last_limit p.x j b ?_ ha h hd sp (by norm_num)
  norm_num [coeff,farFee,rightFee,extra,prep,lane,aliceFee]
  linarith

#print axioms bill
end
end MIPStar.Connes.Phase3Wing.Ray
