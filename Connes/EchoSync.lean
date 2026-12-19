import Connes.EchoTwin
import Connes.Taper.LineCheck
import Connes.Twine.ShortCheck

/-! ECHO §8. The event strategy is synchronous on the whole union
of the questions. This includes all the original binary questions. -/
namespace MIPStar.Connes.Echo
open Square Trit Wire Clip
open Win hiding K size
noncomputable section

variable {n m w l : ℕ} [NeZero l] {c : Board n m} {p : Plan n w}
  {s : Scheme l w} {o : Fin l → Origin n m w}
  {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {j : G}

attribute [local irreducible] effect in
theorem model (e : honest c p s o = true) (g : valid c p = true)
    (hl : j ≠ 1) (h2 : j*j = 1) (hc : ∀ r : G, j*r = r*j)
    (u : ∀ y i, c.col y = some i → ∀ q, z y q = 1) (h : c.Fits j z v)
    (b : Bool ≃ Fin 2) : SyncScore.Model (Clip.game s).toGame b := by
  refine latent (sheet (Clip.rules s)).played b (twin c p o z v hl) (.inl 0) Sum.inl Sum.inr
    (fun i => (o i).pack) (fun y => send c (p.rep y)) (twin_agrees c p o z v hl hc) ?_
  intro a y i t pos bad
  obtain ⟨r,k,rfl,rfl,f⟩ := failure (Clip.rules s) a y _ _ pos bad
  obtain ⟨x,d,q,hx,l⟩ := occurrence e k
  obtain ⟨z₀,k⟩ := Wire.identify u h g x d hx t
  rw [q] at z₀ k
  change r.accept ((o r.x).pack i) (send c (p.rep r.y) t) = false at f
  rw [z₀] at f
  change effect .L (potential c z v ((o r.x).left,0)) (Trit.scale c ((o r.x).left,0))
    (view c ((o r.x).left,0) i) (right c v (p.rep r.y) t (state j)) = 0
  rw [k]
  cases t₀ : (o r.x).left with
  | inl x' =>
    obtain ⟨rfl,v₀⟩ := by_gate t₀ l f
    exact zero_row h2 hc _ _ _ _ v₀
  | inr y' =>
    obtain ⟨rfl,v₀⟩ := by_box t₀ l f
    exact shadow h2 hc u h _ _ _ _ v₀

open Twine Taper

theorem line_model : SyncScore.Model Line.game.toGame (BinaryScore.bits rfl) := by
  obtain ⟨G,_,⟨v⟩⟩ := Twine.solution
  exact model Line.honest Pins.valid v.base.nontrivial v.base.involution v.base.central
    (Frame.magic v) (Frame.fits v) _

theorem short_model : SyncScore.Model Short.game.toGame (BinaryScore.bits rfl) := by
  obtain ⟨G,_,⟨v⟩⟩ := Twine.solution
  exact model Short.honest Pins.valid v.base.nontrivial v.base.involution v.base.central
    (Frame.magic v) (Frame.fits v) _

#print axioms model
#print axioms line_model
#print axioms short_model
end
end MIPStar.Connes.Echo
