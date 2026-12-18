module

public import Connes.DoublePlacement

@[expose] public section
/-! SHARD §1. An occurrence of a row can transmit just one bit.
Its representative on the same side always transmits the full answer. -/
namespace MIPStar.Connes.Shard
open Square Double
open Win (sign)
variable {n m : ℕ}

def clip (j : Option J) (i : I) : I :=
  match j with
  | none => i
  | some r => if sign i r then 1 else 0

structure Sheet (n m : ℕ) where
  p : Plan n m
  part : Slot → Option J
  tag : Slot → Slot
  bit : Slot → I → I

namespace Sheet
variable (s : Sheet n m) (w : Roles) (c : Weft.Play n m)

def read (u : Slot) := clip (s.part u)

/-- Accept a partial report if some completion passes the old test. -/
def board : Test := fun u v a b =>
  decide (∃ i : I, s.read u i = s.read u a ∧ s.p.board c u v i b = true)

theorem refine_old {u v : Slot} {a b : I} (h : s.board c u v a b = false) :
    s.p.board c u v a b = false := by
  apply Bool.eq_false_iff.mpr
  intro t
  exact (of_decide_eq_false h) ⟨a,rfl,t⟩

def safe (x : Fin n) (y : Fin m) (u : Slot) :=
  ∀ a b i, s.read u i = s.read u a → c.check x y i b = c.check x y a b

def sees (u : Slot) :=
  ∀ i j, s.p.board c u (s.tag u) i j = true → s.read u i = s.bit u j

instance (x : Fin n) (y : Fin m) (u : Slot) : Decidable (s.safe c x y u) := by
  unfold safe
  infer_instance
instance (u : Slot) : Decidable (s.sees c u) := by unfold sees; infer_instance

def covers (x : Fin n) (y : Fin m) : Prop :=
  let u := s.p.pass x y
  s.p.left u = some x ∧ reach w u (s.p.y y) ∧
    (u = s.p.x x ∨
      (reach w (s.p.x x) (s.tag u) ∧ reach w u (s.tag u) ∧
        s.sees c u ∧ (s.part u = none ∨ s.safe c x y u)))

instance (x : Fin n) (y : Fin m) : Decidable (s.covers w c x y) := by
  unfold covers
  dsimp only
  infer_instance

structure Valid : Prop where
  first : ∀ x, s.p.left (s.p.x x) = some x ∧ s.part (s.p.x x) = none
  last : ∀ y, s.p.right (s.p.y y) = some (.inl y)
  all : ∀ x, ∀ y ∈ c.choices x, s.covers w c x y

theorem validate
    (x : ∀ i, s.p.left (s.p.x i) = some i ∧ s.part (s.p.x i) = none)
    (y : ∀ j, s.p.right (s.p.y j) = some (.inl j))
    (h : ∀ i, (c.choices i).all (fun j => decide (s.covers w c i j)) = true) :
    s.Valid w c :=
  ⟨x,y,fun i j hj => of_decide_eq_true ((List.all_eq_true.mp (h i)) j hj)⟩

#print axioms validate
end Sheet
end MIPStar.Connes.Shard
