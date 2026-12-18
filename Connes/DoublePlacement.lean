module

public import Connes.DoubleRules

@[expose] public section
/-! DOUBLE §3. A row may occur at many slots. Any departure
from its designated slot requires a common equality test. -/
namespace MIPStar.Connes.Double
open Square
variable {n m : ℕ}

structure Plan (n m : ℕ) where
  left : Slot → Option (Fin n)
  right : Slot → Option (Fin m ⊕ Fin n)
  x : Fin n → Slot
  y : Fin m → Slot
  pass : Fin n → Fin m → Slot
  mirror : Fin n → Slot

namespace Plan
variable (p : Plan n m) (w : Roles) (c : Weft.Play n m)

def verify (x : Fin n) (y : Fin m ⊕ Fin n) (a b : I) : Bool :=
  Sum.elim (fun i => c.check x i a b) (fun i => decide (x = i → a = b)) y

def board : Test := fun u v a b =>
  match p.left u, p.right v with
  | some x, some y => verify c x y a b
  | _, _ => true

def covered (x : Fin n) (y : Fin m) : Prop :=
  let u := p.pass x y
  p.left u = some x ∧ reach w u (p.y y) ∧
    (u = p.x x ∨ (p.right (p.mirror x) = some (.inr x) ∧
      reach w (p.x x) (p.mirror x) ∧ reach w u (p.mirror x)))

instance (x : Fin n) (y : Fin m) : Decidable (p.covered w x y) := by
  unfold covered
  dsimp only
  infer_instance

structure Valid : Prop where
  first : ∀ x, p.left (p.x x) = some x
  last : ∀ y, p.right (p.y y) = some (.inl y)
  all : ∀ x, ∀ y ∈ c.choices x, p.covered w x y

end Plan
end MIPStar.Connes.Double
