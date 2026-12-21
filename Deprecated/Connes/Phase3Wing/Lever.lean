import Connes.Phase3Wing.Seed
import Connes.Twine.Rate
import Deprecated.Connes.Phase3Wing.EarlyPass
import Deprecated.Connes.EnergyBlocks

/-! Isolate the cost of a single shared report. Only the two comparisons
that refer to it and the commutator with its second control need to
pay the price of reconstructing a new mirror. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
variable {d k w : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {g : Registers T Q δ} {p q a b : Pin w} {X Y : Obs d} {B : M k}
set_option maxHeartbeats 1200000

def Joint (T : Rect d k) (δ : ℝ) (P V W : U d) :=
  Square.Close (660480*δ) (L V (T+L P T)) (L W (T+L P T))

structure Pivot (g : Registers T Q δ) (p q a b : Pin w) (S : U d) : Prop where
  first : Joint T δ (g.u p) (g.u q) S
  second : Joint T δ (g.u a) (g.u b) S
  commute : AtVec T (1318912*δ) (g.u a * S) (S * g.u a)

theorem joint {P : M d} (sp : IsStarProjection P) (sb : IsStarProjection B)
    (m : Square.Close (40*(644*δ)) (P*T) (T*B))
    (h : Meet T X (Clip.read Q p) B δ)
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) δ) :
    Joint T δ (g.u p) (g.u q) (Cross.sign sp) ∧
    AtVec T (1318912*δ) (g.u p * Cross.sign sp) (Cross.sign sp * g.u p) := by
  have n := g.nonneg
  have t : Meet T X (Clip.read Q p) B (644*δ) :=
    ⟨h.key.mono (by linarith),h.on.trans (by linarith),h.off.trans (by linarith)⟩
  have j := g.left_proj p
  have k := Clip.proj Q p
  have e := (g.agree p).mono (show 40*δ ≤ 40*(644*δ) by linarith)
  have z := Cross.restrictive j sp k sb e m t (by positivity)
  have r := Cross.restrictive j (g.left_proj q) k (Clip.proj Q q) (g.agree p) (g.agree q) u n
  refine ⟨(r.trans z.symm).mono (by linarith),?_⟩
  exact (Cross.commute j sp k sb e m (near_of_meet t k sb sp m) (by positivity)).mono
    (by linarith)

theorem pivot (c : Slide T (35936*δ) (g.u a) (g.u p) true)
    (sb : IsStarProjection B)
    (h : Meet T X (Clip.read Q p) B δ)
    (u : Meet T X (Clip.read Q p) (Clip.read Q q) δ)
    (j : Meet T Y (Clip.read Q a) B δ)
    (v : Meet T Y (Clip.read Q a) (Clip.read Q b) δ) :
    ∃ S, Pivot g p q a b S := by
  have n := g.nonneg
  have z := half_anti (g.left_proj a) (g.left_proj p) c
  have r := weight_transfer (g.left_proj a) (g.left_proj p) (Clip.proj Q a)
    (Clip.proj Q p) (g.agree a) (g.agree p)
  have e := weight_transfer (active_proj Y) (active_proj X) (Clip.proj Q a)
    (Clip.proj Q p) j.key h.key
  have m := (e.trans r.symm).trans z
  rw [← seen_sum Y 0,← seen_sum X 0] at m
  obtain ⟨P,sp,x⟩ := Balance.activate (port j (Clip.proj Q _) sb) (port h (Clip.proj Q _) sb) n sb m
  have y : Square.Close (40*(644*δ)) (P*T) (T*B) := x.mono (by linarith)
  obtain ⟨k,l⟩ := joint (g:=g) sp sb y j v
  exact ⟨Cross.sign sp,(joint (g:=g) sp sb y h u).1,k,l⟩

end
end MIPStar.Connes.Phase3Wing.Balance
