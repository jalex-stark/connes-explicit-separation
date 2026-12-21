import Connes.Phase3Gap.Layer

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

def Grid.via (g : Grid X Y) (m : Mask X Y) (x : X) (y : Y) (p : X × Y) : Prop :=
  g.r p.1 = g.r x ∧ g.c p.2 = g.c y ∧ m x p.2 ∧ m p.1 p.2 ∧ m p.1 y

instance [∀ x y, Decidable (m x y)] (x : X) (y : Y) (p : X × Y) :
    Decidable (g.via m x y p) := by unfold Grid.via; infer_instance

def Grid.indirect (g : Grid X Y) (m : Mask X Y) : Mask X Y :=
  fun x y => ∃ p, g.via m x y p

theorem Grid.routing (left : X → J → X × Y) (right : J → Y → X × Y)
    (a : ∀ x i, g.via m x (g.y i) (left x i))
    (b : ∀ j y, g.via m (g.x j) y (right j y)) :
    g.Covers (g.indirect m) :=
  ⟨fun x i => ⟨_,a x i⟩,fun j y => ⟨_,b j y⟩⟩

theorem Links.hop (s : Links m g P Q T θ) :
    Links (g.indirect m) g P Q T (3*θ) := by
  refine ⟨mul_nonneg (by norm_num) s.pos,?_⟩
  rintro x y ⟨p,hr,hc,h₁,h₂,h₃⟩ b
  have a := s.link _ _ h₁ b
  have z := s.link _ _ h₂ b
  have e := s.link _ _ h₃ b
  rw [hc] at a
  rw [hr,hc] at z
  rw [hr] at e
  exact ((a.trans z.symm).trans e).mono (by linarith)

def Links.core (s : Links m g P Q T θ) (h : ∀ i j, m (g.x i) (g.y j)) :
    Snap T (2*θ) where
  p i := (P (g.x i)).obs Prod.fst
  q j := (Q (g.y j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  link i j b := by
    rw [pick_obs,pick_obs,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    have e := s.link _ _ (h i j) b
    rw [g.rx,g.cy] at e
    exact e

#print axioms Links.hop
end
end MIPStar.Connes.Phase3Gap
