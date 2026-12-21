import Deprecated.Connes.Phase3Wing.Guide

/-! A quantitative cut for retained-pair guides. Use the paid requests
directly, so a synthesized pair never inherits the completion budget. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Crown Prism
noncomputable section
variable {d k l w n m a b j r i t u : ℕ} {δ η : ℝ}
  {Q : Clip.Bits w k} {s : Scheme l w} {s' : Scheme u w} {f : Plan l w}
  {T : Rect d k} {g : Registers T Q δ}
  {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}

theorem cut (h : Verified g s) (e : Extra g s' η) (b₀ : 640*δ ≤ η)
    (j : directPairs l z = true) (a : permits (Fin.append s s') z = true)
    (v : Clip.enough (Fin.append s s') z c p = true)
    (b₂ : Wire.usable c = true) (read : Reading c b) (ht : size T = 1)
    (q : 2400*η ≤ tiny (r+b)) : Witness (tiny r) := by
  obtain ⟨w⟩ := play h e b₀ j a v
  obtain ⟨d',k',Z,hz,⟨q'⟩⟩ := Wire.simulation w ht b₂
  exact read q' hz (by linarith only [q])

theorem retained_forbids
    (path : Route s f i a) (e : complete f i = true) (v : Completes s s' t)
    (x : directPairs l z = true) (y : permits (Fin.append s s') z = true)
    (b₁ : Clip.enough (Fin.append s s') z c p = true) (b₂ : Wire.usable c = true)
    (read : Reading c b) (deny : ¬ Witness (tiny r)) :
    Refutes s (r+b+12+width t+a) := by
  intro d k T P Q ht ε
  obtain ⟨g,h⟩ := registers path e ε (tiny_pos _).le
  apply deny (Phase3Wing.cut h (s':=s') (η:=512*price _ (budget t)) (v g h) ?_
    x y b₁ b₂ read ht ?_)
  · have u := price_base g.nonneg (budget t)
    linarith only [g.nonneg,u]
  · rw [price_width,← mul_assoc _ (2^a : ℝ),← pow_add]
    have hp := tiny_pos (r+b+12+width t+a)
    refine le_trans ?_ (tiny_mul (m:=12+(width t+a)) (n:=r+b+12+width t+a) (by omega))
    rw [pow_add _ 12,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms retained_forbids
end
end MIPStar.Connes.Phase3Wing
