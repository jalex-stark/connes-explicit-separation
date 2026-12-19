import Connes.Phase3Wing.Fiber

/-! Condition on the first bit before summing the losses of the
individual branches. -/
namespace MIPStar.Connes.Phase3Wing.Fiber
open Square Matrix AltPort Trit Wire Refine
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768
variable {d k w n m : ℕ} {T : Rect d k} {δ η : ℝ}
  {s : Plan n w} {c : Board n m} {t : Play c s T η}

theorem loses (b : Keys t δ) (x : Fin n) {h j : J} (u : key c x ≠ h) (v : live c x h = true)
    (e : live c x j = true) (p i r : K) (g : split j (label (key c x) p i) ≠ r) :
    size (T*t.W x j r*t.D x h p i) ≤ 8/3*η+4*δ := by
  let y := label (key c x) p i
  let Y := T*t.W x j r*t.W x (key c x) p*t.W x h (split h y)
  have z := compl (b.row x 0)
  rw [Play.W,reply,← pick_other] at z
  have l := z.trans (b.row x 1).symm
  have f := (((l.rproj (t.proj x j r)).rproj (t.proj x (key c x) p))).rproj
    (t.proj x h (split h y))
  have k : Square.Close (2*δ) ((1-active (t.X x 0))*Y) (active (t.X x 1)*Y) := by
    simpa only [Matrix.mul_assoc, Y, two_mul] using f
  have bound (a h' : K) :
      size (t.F x a h'*Y)^2 ≤ (cost (key c x) j y r a h'*η+δ)^2 := by
    have w := Refine.reject b x u v e _ _ g a h'
    rw [split_label] at w
    apply pow_le_pow_left₀ (rectHSNorm_nonneg _ _)
    simpa only [Y,y,Matrix.mul_assoc] using w
  have f₀ := add_le_add (bound 0 0) (bound 0 1)
  have f₁ := add_le_add (bound 1 0) (bound 1 1)
  have q := (add_le_add f₀ f₁).trans (energy (tally _ _ _ _ g) (squared _ _ _ _ g)
    t.nonneg b.nonneg)
  have ne : 0 ≤ 8/3*η+2*δ := by have := t.nonneg; have := b.nonneg; positivity
  rw [t.decode x u,← Matrix.mul_assoc]
  exact (assemble ne b.nonneg k q).trans (by linarith only)

#print axioms loses
end
end MIPStar.Connes.Phase3Wing.Fiber
