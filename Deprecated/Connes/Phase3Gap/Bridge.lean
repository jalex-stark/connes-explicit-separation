import Connes.Phase3Gap.Bridge
import Deprecated.Connes.Phase3Gap.Layer

/-! Declarations formerly in `Connes.Phase3Gap.Bridge` that no main theorem uses. -/

/-! Sparse crossings can be joined within their color classes. The nine
central comparisons may have shorter paths than the comparisons needed
only to replace a repeated question by its representative. -/
namespace MIPStar.Connes.Phase3Gap
open Square Matrix AltPort Mux Phase3Small
open Tradeoff.SingleRect (cut')
open Double (bitA bitB)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {T : Rect d k} {δ θ η : ℝ}
    {m : Mask X Y} {g : Grid X Y}
    {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

theorem bridged {n : Mask X Y}
    (s : Errors m (g.check V) P Q T δ) (t : Links m g P Q T θ)
    (v : g.Covers (g.indirect m)) (u : Links n g P Q T η)
    (h : ∀ i j, n (g.x i) (g.y j)) (ht : size T = 1) (he : 5000*(2*η) ≤ 1)
    {ρ : ℝ} (bound : 254*η + 72*θ + 3*δ ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ := by
  obtain ⟨l⟩ := fast_exists (u.core h) ht he
  refine ⟨l.state, fun x => l.left (g.r x.1,x.2) ((P x.1).post Prod.snd),
    fun y => l.right (g.c y.1,y.2) ((Q y.1).post Prod.snd), l.norm, ⟨?_,?_⟩⟩
  · linarith only [s.pos,t.pos,u.pos,bound]
  intro U H _ _ _ _ x y e f z a b bad
  rw [FastLift.left,FastLift.right,read_pull,read_pull]
  apply le_trans _ (show 127*(2*η)+3*(8*(3*θ)+δ) ≤ ρ by linarith only [bound])
  have hp : 0 ≤ 8*(3*θ)+δ := by linarith only [s.pos,t.pos]
  apply l.send _ _ e.2 _ _ _ _ hp
  rw [twice,twice]
  have r := (((t.hop.replace v x.1 y.1 x.2 y.2).lproj
    (((P x.1).post (f ∘ Prod.snd)).proj a)).rproj
      (((Q y.1).post (z ∘ Prod.snd)).proj b)).bound
  exact r.trans (add_le_add (s.preimage x.1 y.1 x.2 y.2 e.1 f z a b bad) le_rfl
    |>.trans (add_comm δ (8*(3*θ))).le)

#print axioms bridged
end
end MIPStar.Connes.Phase3Gap
