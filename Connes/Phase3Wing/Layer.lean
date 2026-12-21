import Connes.Phase3Wing.Port

/-! In a rectangular game all port comparisons are directly tested.
The new mirror therefore uses the original comparison errors even
when finding its range required a much more expensive identity. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Crown Prism BlockWing
noncomputable section
variable {d k l w n t a u : ℕ} {δ η : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}
set_option maxHeartbeats 1800000

def Actual (s : Scheme l w) (T : Rect d k) (X : Fin l → Obs d) (Q : Clip.Bits w k)
    (δ : ℝ) := ∀ r ∈ rules s, ∀ i j, r.accept i j = false →
      size (face (X r.x) i*T*reply (Q r.y) j) ≤ δ

theorem Actual.mono (e : Actual s T X Q δ) (h : δ ≤ η) : Actual s T X Q η :=
  fun r hr i j t => (e r hr i j t).trans h

theorem Actual.test (e : Actual s T X Q δ) (y : Fin w) : Tested s T X y (Q y) δ := by
  intro r hr he
  rw [← he]
  exact e r hr

theorem Actual.cut (e : Actual s T X Q δ) (v : valid s f = true) (n : ℕ) :
    Raw T Q X (Prism.cut s f n) δ := by
  apply read_raw
  intro r hr
  exact e r (restrict_rules v hr).1

end
end MIPStar.Connes.Phase3Wing
