import Connes.Phase3Wing.CleanPath
import Deprecated.Connes.Phase3Wing.CleanGuide

/-! Declarations formerly in `Connes.Phase3Wing.CleanPath` that no main theorem uses. -/

/-! At most one component of a losing three-projection path needs
both secondary tests. The other components are rejected at the first
or the primary comparison. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Square Matrix AltPort Trit Wire
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 32768
variable {d k w n m : ℕ} {T : Rect d k} {δ η : ℝ}
  {s : Plan n w} {c : Board n m} {t : Play c s T η}

theorem sum_four {A B C D : Rect d k} {a b c d : ℕ}
    (x : size A ≤ a*η+δ) (y : size B ≤ b*η+δ) (u : size C ≤ c*η+δ)
    (v : size D ≤ d*η+δ) (n : 0 ≤ η) (s : a+b+(c+d) ≤ 5) :
    size (A+B+(C+D)) ≤ 5*η+4*δ := by
  apply (rectHSNorm_add_le _ _ _).trans
  have g := add_le_add ((rectHSNorm_add_le _ _ _).trans (add_le_add x y))
    ((rectHSNorm_add_le _ _ _).trans (add_le_add u v))
  apply g.trans
  have h : (a:ℝ)+b+(c+d) ≤ 5 := by exact_mod_cast s
  linarith only [mul_le_mul_of_nonneg_right h n]

theorem loses (b : Keys t δ) (x : Fin n) {h j : J} (u : key c x ≠ h) (v : live c x h = true)
    (e : live c x j = true) (p i r : K) (g : split j (label (key c x) p i) ≠ r) :
    size (T*t.W x j r*t.D x h p i) ≤ 5*η+6*δ := by
  have a := Refine.reject b x u v e _ _ g
  rw [split_label] at a
  have y := ((b.row x 0).add (b.row x 1)).symm
  rw [Play.W,Play.W,← Matrix.mul_add,reply_add,Matrix.mul_one] at y
  have m : Square.Close (δ+δ) T
      (t.F x 0 0*T+t.F x 0 1*T+(t.F x 1 0*T+t.F x 1 1*T)) := by
    rw [← Matrix.add_mul,← Matrix.add_mul]
    exact y
  have z := (((m.rproj (t.proj x j r)).rproj (t.proj x (key c x) p))).rproj
    (t.proj x h (split h (label (key c x) p i)))
  simp only [Matrix.add_mul] at z
  rw [t.decode x u,← Matrix.mul_assoc]
  exact z.bound.trans ((add_le_add (sum_four (a 0 0) (a 0 1) (a 1 0) (a 1 1)
    t.nonneg (tally _ _ _ _ g)) le_rfl).trans (by linarith))

#print axioms loses
end
end MIPStar.Connes.Phase3Wing.Refine
