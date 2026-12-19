import Connes.Phase3Wing.VeinEvidence
import Connes.Phase3Wing.Tint
import Connes.Twine.Rate

/-! Isolate the cost of a single shared report. Only the two comparisons
that refer to it and the commutator with its second control need to
pay the price of reconstructing a new mirror. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k w : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q a b : Pin w} {X Y : Obs d} {B : M k}
set_option maxHeartbeats 1200000

open Foil.Tint

theorem joint {P : M d} (sp : IsStarProjection P) (sb : IsStarProjection B)
    (m : Square.Close (40*(900*δ)) (P*T) (T*B))
    (h : Meet T X (Clip.read Q p) B (12/5*δ))
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) (12/5*δ)) :
    Joint T δ (g.u p) (g.u q) (Cross.sign sp) ∧
    AtVec T (412592*δ) (g.u p * Cross.sign sp) (Cross.sign sp * g.u p) := by
  have j := g.left_proj p
  have k := Clip.proj Q p
  have z := Vein.restricted j sp k sb (g.agree p) m h
  have r := Vein.restricted j (g.left_proj q) k (Clip.proj Q q) (g.agree p) (g.agree q) u
  refine ⟨(r.trans z.symm).mono (by linarith only [g.nonneg]),?_⟩
  exact (Vein.interchange j sp k sb (g.agree p) m h).mono (by linarith only [g.nonneg])

theorem pivot (c : Slide T (35936*δ) (g.u a) (g.u p) true)
    (sb : IsStarProjection B)
    (h : Meet T X (Clip.read Q p) B (12/5*δ))
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) (12/5*δ))
    (j : Meet T Y (Clip.read Q a) B (12/5*δ))
    (v : Meet T Y (Clip.read Q a) (Clip.read Q b) (12/5*δ)) :
    ∃ S, Pivot g p q a b S := by
  have n := g.nonneg
  have z := half_anti (g.left_proj a) (g.left_proj p) c
  have r := weight_transfer (g.left_proj a) (g.left_proj p) (Clip.proj Q a)
    (Clip.proj Q p) (g.agree a) (g.agree p)
  have e := weight_transfer (active_proj Y) (active_proj X) (Clip.proj Q a)
    (Clip.proj Q p) j.key h.key
  have m := (e.trans r.symm).trans z
  rw [← seen_sum Y 0,← seen_sum X 0] at m
  obtain ⟨P,sp,x⟩ := Balance.activate (port j (Clip.proj Q _) sb) (port h (Clip.proj Q _) sb) (by positivity) sb m
  have y : Square.Close (40*(900*δ)) (P*T) (T*B) := x.mono (by linarith)
  obtain ⟨k,l⟩ := joint (g:=g) sp sb y j v
  exact ⟨Cross.sign sp,(joint (g:=g) sp sb y h u).1,k,l⟩

#print axioms pivot
end
end MIPStar.Connes.Phase3Wing.Vein
