module

public import LeanMipstar.Game.Defs

@[expose] public section
/-! Four-coordinate tests from SQUARES.md §1, with corners in Gray order.
All sign bits are negative exactly when the Boolean is true. -/
namespace MIPStar.Connes.Win

/-- Alice's answer gives two bits followed by their sum modulo two. -/
def sign (a : Fin 4) (t : Fin 3) : Bool :=
  let x := decide (2 ≤ a.val)
  let y := decide (a.val % 2 = 1)
  if t = 0 then x else if t = 1 then y else x ^^ y

/-- Bob's last column reverses the parity of the third entry. -/
def colsign (b : Fin 4) (c r : Fin 3) : Bool :=
  sign b r ^^ decide (c = 2 ∧ r = 2)

/-- Convert a first-row answer to its vertex in Gray order. -/
def gray (a : Fin 4) : Fin 4 :=
  if a = 2 then 3 else if a = 3 then 2 else a

/-- Physical side chosen by Bob. Only magic column 1 swaps the order. -/
def side (c : Option (Fin 3)) (b : Fin 4) : Fin 2 :=
  if sign b 0 ^^ decide (c = some 1) then 1 else 0

/-- Matching endpoints in increasing order, with the side indexed physically. -/
def ends (m : Fin 3) (p : Fin 2) : Fin 4 × Fin 4 :=
  if m = 0 then if p = 0 then (0,1) else (2,3)
  else if m = 1 then if p = 0 then (1,2) else (0,3)
  else if p = 0 then (0,2) else (1,3)

variable {G : Type} [Group G]

/-- A comparison that must have zero probability. The box labels are oriented
from the smaller endpoint to the larger one, including for magic columns. -/
inductive Forbidden (j : G) (r : Option (Fin 3)) (v : Fin 4 → G)
    (c : Option (Fin 3)) (m : Fin 3) (z : Fin 2 → G) (a b : Fin 4) : Prop where
  | magic (i k : Fin 3) (hr : r = some i) (hc : c = some k)
      (bad : sign a k ≠ colsign b k i)
  | miss (hr : r = some 0)
      (lo : gray a ≠ (ends m (side c b)).1) (hi : gray a ≠ (ends m (side c b)).2)
  | gate (f : Bool) (hr : r = none)
      (edge : v (ends m (side c b)).1 * (v (ends m (side c b)).2)⁻¹ =
        (if f then j else 1) * z (side c b))
      (bad : (sign a m ^^ f) ≠ sign b 1)

/-- Generic perfect commuting strategy of SQUARES.md §2. Magic columns have
identity labels. No compatibility between distinct gates needs to be assumed. -/
def Statement : Prop :=
  ∀ {G : Type} [Group G] (j : G), j ≠ 1 → j * j = 1 → (∀ g : G, j*g = g*j) →
    ∀ {A B : Type} (ra : A → Option (Fin 3)) (gate : A → Fin 4 → G)
      (cb : B → Option (Fin 3)) (color : B → Fin 3) (box : B → Fin 2 → G),
    (∀ y k, cb y = some k → color y = k ∧ ∀ p, box y p = 1) →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (S : CoStrategy A B (Fin 4) (Fin 4) H),
      ∀ x y a b, Forbidden j (ra x) (gate x) (cb y) (color y) (box y) a b →
        S.corr x y a b = 0

end MIPStar.Connes.Win
