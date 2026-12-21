import Connes.Phase3Small.Isolate

/-! Carry both the rejected rectangles and all routed comparison
functions, accounting for the measurement cost only once in the latter. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Test Slot marks yes)
open Mux (Meter)
open Nine (read_pull twice)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Frame} {c : Test}

structure Rich (w : Frame) (c : Test) (T : Rect d k) (δ : ℝ) extends Delivered w c T (846*δ) where
  nonneg : 0 ≤ δ
  agrees : ∀ (u v : Slot), w.usable u v → ∀ (f g : I → I),
    (∀ i j, c u v i j = true → f i = g j) → ∀ x : I,
    Square.Close (902*δ) (((a u).post f).P x*T) (T*((b v).post g).P x)

namespace Aligned
variable (s : Aligned p c T δ) (r : p.Centers) (l : FastLift (s.square r))

theorem local_bound {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u v : Slot) (h : p.usable u v) (f : I → A) (g : I → B) (a : A) (b : B)
    (z : ∀ i j, f i = a → g j = b → c u v i j = false) :
    size (((s.p u.1).post (f ∘ Prod.snd)).P a *
      (((s.square r).p (p.w.row u.1)).P u.2 * T * ((s.square r).q (p.w.col v.1)).P v.2) *
      ((s.q v.1).post (g ∘ Prod.snd)).P b) ≤ 28*δ := by
  have t := (((s.exact_pair r u v h).lproj
    (((s.p u.1).post (f ∘ Prod.snd)).proj a)).rproj
      (((s.q v.1).post (g ∘ Prod.snd)).proj b)).bound
  apply t.trans
  have m := s.toMiddle.raw u v h f g a b z
  linarith only [m]

theorem marks_post (u : Meter I d) (f : I → I) (a : I) :
    (u.post f).P a = (u.post (marks a ∘ f)).P true := by
  rw [← twice,yes,twice,Function.id_comp]

end Aligned
end
end MIPStar.Connes.Phase3Small
