import Connes.Phase3Small.Weighted

/-! A site may expose its second comparison sign only on one branch
of the first.  The ordinary frame gives the always-visible signs.
The extra conditions certify a class on which the other comparison
can be used and provide a short route for it. -/
namespace MIPStar.Connes.Phase3Small
open Square
open Double (Slot Reply Readout Letter Test bitA bitB)
open Duo (Site edge)

structure Mask where
  p : Frame
  left : Site → I → Label
  right : Site → I → Label
  broadA : ∀ u a b, left u a = left u b → p.left u a = p.left u b
  broadB : ∀ v a b, right v a = right v b → p.right v a = p.right v b

namespace Mask
variable (g : Mask) (c : Test) {l t : ℕ}

def test (u v : Site) (i j : Letter) : Bool :=
  decide (∃ a b : I, g.left u a = g.left u i.1 ∧ g.right v b = g.right v j.1 ∧
    g.p.cross u v a b ∧ c (u,a) (v,b) i.2 j.2 = true)

def check (x y : J) (a b : Reply) : Bool :=
  decide (edge (x,a.1) (y,b.1)) && g.test c (x,a.1) (y,b.1) a.2 b.2

noncomputable def played (f : Readout l) (h : Readout t) :
    Game J J (Fin l) (Fin t) where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V x y a b := g.check c x y (f x a) (h y b)

theorem total (f : Readout l) (h : Readout t) : (g.played c f h).total = 9 := by
  simp [Game.total, played, J]
  norm_num

theorem weaker {x y : J} {a b : Reply} (h : g.p.check c x y a b = false) :
    g.check c x y a b = false := by
  apply Bool.eq_false_iff.mpr
  intro r
  rw [check,Bool.and_eq_true,test] at r
  have t := r.1
  have r := of_decide_eq_true r.2
  obtain ⟨i,j,e,f,v,w⟩ := r
  apply Bool.false_ne_true
  rw [← h,Frame.check,Bool.and_eq_true,Frame.test]
  refine ⟨t,decide_eq_true ?_⟩
  exact ⟨i,j,g.broadA _ _ _ e,g.broadB _ _ _ f,v,w⟩

def usable (u v : Slot) : Prop :=
  Double.reach g.p.w u v ∧
  ∀ i j, g.left u.1 i = g.left u.1 u.2 → g.right v.1 j = g.right v.1 v.2 →
    g.p.cross u.1 v.1 i j → i = u.2 ∧ j = v.2

instance (u v : Slot) : Decidable (g.usable u v) := by unfold usable; infer_instance

def Same (f h : I → Label) (i : I) : Prop :=
  ∀ a, f a = f i ↔ h a = h i

def Branch (f h : I → Label) (k z : I → Bool) (i : I) : Prop :=
  (∀ a, h a = h i ↔ k a = k i) ∧
  (∀ a, f a = f i ↔ h a = h i ∧ z a = z i) ∧
  (∀ a b, h a = h i → f a = f b → z a = z b)

instance (f h : I → Label) (k z : I → Bool) (i : I) : Decidable (Branch f h k z i) :=
  by unfold Branch; infer_instance
instance (f h : I → Label) (i : I) : Decidable (Same f h i) :=
  by unfold Same; infer_instance

variable (r : g.p.Centers)

def first (u : Site) (i : I) (j : J) (a b : Site) : Prop :=
  Same (g.left u) (g.p.left u) i ∨
    (Branch (g.left u) (g.p.left u) (bitA (g.p.a u).1) (bitA j) i ∧
    g.p.w.row a = g.p.w.row u ∧ g.p.w.col b = j ∧ edge u b ∧
    (∀ y z, g.right b y = g.right b z → bitB j (g.p.w.row u) y = bitB j (g.p.w.row u) z) ∧
    g.p.link a b ∧ g.p.link a (r.y j))

def last (v : Site) (i : I) (j : J) (a b : Site) : Prop :=
  Same (g.right v) (g.p.right v) i ∨
    (Branch (g.right v) (g.p.right v) (bitB (g.p.w.col v) (g.p.b v).1)
      (bitB (g.p.w.col v) j) i ∧
    g.p.w.row a = j ∧ g.p.w.col b = g.p.w.col v ∧ edge a v ∧
    (∀ y z, g.left a y = g.left a z → bitA (g.p.w.col v) y = bitA (g.p.w.col v) z) ∧
    g.p.link a b ∧ g.p.link (r.x j) b)

instance (u : Site) (i : I) (j : J) (a b : Site) : Decidable (g.first r u i j a b) :=
  by unfold first; infer_instance
instance (u : Site) (i : I) (j : J) (a b : Site) : Decidable (g.last r u i j a b) :=
  by unfold last; infer_instance

structure Paths : Prop where
  left : ∀ u i, ∃ j a b, g.first r u i j a b
  right : ∀ v i, ∃ j a b, g.last r v i j a b

#print axioms weaker
end Mask
end MIPStar.Connes.Phase3Small
