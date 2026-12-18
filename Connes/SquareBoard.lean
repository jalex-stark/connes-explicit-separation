module

public import Connes.SquareSide

@[expose] public section
/-! SQUARES §1. A finite game table with separate question indices for
rows, columns, gates and boxes. All answer bits are computed directly. -/
namespace MIPStar.Connes.Square

open Win

/-- The row, column, matching and slot tables. A filled slot specifies
one Bob question and the optional change of sign in this occurrence. -/
structure Board (n m : ℕ) where
  row : Fin n → Option J
  col : Fin m → Option J
  color : Fin m → J
  slot : Fin n → J → K → Option (Fin m × Bool)
  X : J → Fin n
  Y : J → Fin m
  rowX : ∀ i, row (X i) = some i
  colY : ∀ i, col (Y i) = some i
  colorY : ∀ i, color (Y i) = i
  matchCol : ∀ y j, col y = some j → color y = j

namespace Board

variable {n m : ℕ} (c : Board n m)

/-- Read a slot as a list of length zero or one. -/
def one (x : Fin n) (j : J) (p : K) : List (Fin m) :=
  ((c.slot x j p).map Prod.fst).toList

def boxes (x : Fin n) := (c.one x 0 0 ++ c.one x 0 1 ++ c.one x 1 0 ++
  c.one x 1 1 ++ c.one x 2 0 ++ c.one x 2 1).dedup

/-- Sample one entry of the concatenated row lists uniformly. -/
def choices (x : Fin n) : List (Fin m) :=
  match c.row x with
  | some i => if i = 0 then List.finRange m else [c.Y 0,c.Y 1,c.Y 2]
  | none => c.boxes x

/-- The comparison bit for one box answer. -/
def check (x : Fin n) (y : Fin m) (a b : I) : Bool :=
  let j := c.color y
  match c.row x with
  | some i =>
    match c.col y with
    | some t => sign a t == colsign b t i
    | none =>
      let e := ends j (side none b)
      decide (i ≠ 0 ∨ gray a = e.1 ∨ gray a = e.2)
  | none =>
    match c.slot x j (side (c.col y) b) with
    | some (z,f) => decide (y ≠ z ∨ (sign a j ^^ f) = sign b 1)
    | none => true

/-- Alice gate x tests the sign of box y on the indicated side. -/
def Edge (x : Fin n) (y : Fin m) (i j : I) (f : Bool) : Prop :=
  c.row x = none ∧ ∃ p : K, OnSide i j (c.color y) p ∧
    c.slot x (c.color y) p = some (y,f)

instance (x : Fin n) (y : Fin m) (i j : I) (f : Bool) :
    Decidable (c.Edge x y i j f) := by unfold Edge; infer_instance

variable {c} {x : Fin n} {y : Fin m} {i j : I} {f : Bool}

theorem Edge.flip (h : c.Edge x y i j f) : c.Edge x y j i f := by
  obtain ⟨a,p,r,s⟩ := h
  exact ⟨a,p,r.flip,s⟩

theorem Edge.ne (h : c.Edge x y i j f) : i ≠ j := by
  obtain ⟨_,p,r,_⟩ := h
  exact different _ _ _ _ r

theorem Edge.sum (h : c.Edge x y i j f) : plus i j = move (c.color y) := by
  obtain ⟨_,p,r,_⟩ := h
  exact joins _ _ _ _ r

theorem Edge.tested (h : c.Edge x y i j f) : y ∈ c.choices x := by
  obtain ⟨a,p,_,s⟩ := h
  have u : y ∈ c.one x (c.color y) p := by simp [one,s]
  simp only [choices,a,boxes,List.mem_dedup,List.mem_append]
  generalize c.color y = t at u
  fin_cases t <;> fin_cases p <;> tauto

theorem first (c : Board n m) (y : Fin m) : y ∈ c.choices (c.X 0) := by
  simp [choices,c.rowX]

theorem tested_magic (c : Board n m) (r v : J) : c.Y v ∈ c.choices (c.X r) := by
  simp only [choices,c.rowX]
  split_ifs
  · simp
  · fin_cases v <;> simp

#print axioms Edge.tested
#print axioms tested_magic

end Board
end MIPStar.Connes.Square
