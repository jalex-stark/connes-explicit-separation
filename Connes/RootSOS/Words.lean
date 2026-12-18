module

public import Connes.RootSOS.Costs
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section
/-! KAZHDAN.md §2, soundness of the bounded area checker. A step inserts
a cyclically shifted signed relator in either direction, then freely cancels.
Only successful paths matter. We assume no completeness of a word algorithm. -/

namespace MIPStar.Connes.RootSOS

abbrev Word := List ℕ

/-- Indices 0 through 5 are positive, 6 through 11 are their inverses. -/
def flip (i : ℕ) : ℕ := if i < 6 then i + 6 else if i < 12 then i - 6 else i

/-- The formal inverse of a word. -/
def rev (w : Word) : Word := w.reverse.map flip

/-- Push one letter at the front, cancelling an inverse pair if possible. -/
def push (i : ℕ) : Word → Word
  | [] => [i]
  | j :: rest => if j == flip i then rest else i :: j :: rest

/-- Cancel adjacent inverse pairs. -/
def red (w : Word) : Word := w.foldr push []

/-- A commutator word, possibly on signed letters. -/
def wc (a b : ℕ) : Word := [a, b, flip a, flip b]

/-- The six relators at a given orientation, in the order of shear_gap.py. -/
def law (i : Fin 6) (t : ℕ) : Word :=
  let a := i.val
  let b := (other i).1.val
  let c := (other i).2.val
  match t with
  | 0 => wc a c
  | 1 => wc b c
  | 2 => wc a b ++ [flip c]
  | 3 => wc a (flip b) ++ [c]
  | 4 => wc (flip a) b ++ [c]
  | _ => wc (flip a) (flip b) ++ [flip c]

/-- Decode a relation number, optional reversal, and cut position. -/
def ins (t : ℕ) : Word :=
  let r := t % 64
  let w := law (Fin.ofNat 6 (r / 6)) (r % 6)
  let v := if (t >>> 6) % 2 == 1 then rev w else w
  let k := (t >>> 7) % 8
  v.drop k ++ v.take k

/-- One insertion at a position, followed by free reduction. -/
def move (w : Word) (t : ℕ) : Word :=
  let p := t >>> 10
  red (w.take p ++ ins t ++ w.drop p)

/-- Read the low thirteen bits per step in reverse chronological order. -/
def walk (w : Word) (code : ℕ) : ℕ → Word
  | 0 => w
  | n+1 => move (walk w (code >>> 13) n) (code % 8192)

variable {G : Type*} [Group G] (u : Fin 6 → G)

/-- Decode a letter. Unused codes act trivially. -/
def letter (i : ℕ) : G :=
  if h : i < 6 then u ⟨i,h⟩
  else if k : i < 12 then (u ⟨i - 6,by omega⟩)⁻¹ else 1

/-- Evaluate a word from left to right. -/
def ev (w : Word) : G := (w.map (letter u)).prod

theorem letter_pos (i : Fin 6) : letter u i.val = u i := by
  simp [letter, i.isLt]

theorem letter_flip (i : ℕ) : letter u (flip i) = (letter u i)⁻¹ := by
  unfold flip letter
  split_ifs <;> first | omega | simp

theorem ev_nil : ev u [] = 1 := rfl

theorem ev_cons (a : ℕ) (w : Word) : ev u (a :: w) = letter u a * ev u w := rfl

theorem ev_single (a : ℕ) : ev u [a] = letter u a := by rw [ev_cons, ev_nil, mul_one]

theorem ev_append (a b : Word) : ev u (a ++ b) = ev u a * ev u b := by
  simp only [ev, List.map_append, List.prod_append]

theorem ev_rev (w : Word) : ev u (rev w) = (ev u w)⁻¹ := by
  induction w with
  | nil => simp [rev, ev_nil]
  | cons a w ih =>
    rw [show rev (a :: w) = rev w ++ [flip a] by simp [rev], ev_append,
      ev_single, letter_flip, ih, ev_cons, mul_inv_rev]

theorem ev_push (a : ℕ) (w : Word) : ev u (push a w) = letter u a * ev u w := by
  cases w with
  | nil => rfl
  | cons b w =>
    by_cases h : b = flip a
    · subst b
      simp only [push, beq_self_eq_true, ↓reduceIte, ev_cons, letter_flip, mul_inv_cancel_left]
    · simp [push, h, ev_cons]

theorem ev_red (w : Word) : ev u (red w) = ev u w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change ev u (push a (red w)) = _
    rw [ev_push, ih, ev_cons]

theorem ev_wc (x y : ℕ) : ev u (wc x y) = comm (letter u x) (letter u y) := by
  simp only [wc, ev_cons, ev_nil, letter_flip, mul_one, comm, mul_assoc]

variable (D : Cost G) {ε : ℝ} (h : AllTriples (Signed (D.Near ε)) u)

theorem Cost.tail (a b : G) : D.dist (a * b⁻¹) 1 = D.dist a b := by
  rw [← D.right b⁻¹ a b, mul_inv_cancel]

theorem Cost.tail_inv (a b : G) : D.dist (a * b) 1 = D.dist a b⁻¹ := by
  rw [← D.right b a b⁻¹, inv_mul_cancel]

theorem Cost.rotate (a b : G) : D.dist (b * a) 1 = D.dist (a * b) 1 := by
  rw [← D.left a (b * a) 1, ← mul_assoc, mul_one,
    ← D.right a (a * b) 1, one_mul]

include h in
theorem law_cost (i : Fin 6) (t : ℕ) : D.dist (ev u (law i t)) 1 ≤ ε := by
  have hi := h i
  unfold law
  dsimp only
  split <;> simp only [ev_append, ev_wc, ev_single, letter_flip, letter_pos]
  · exact hi.ac
  · exact hi.bc
  · rw [D.tail]
    exact hi.ab
  · rw [D.tail_inv]
    exact hi.pn
  · rw [D.tail_inv]
    exact hi.np
  · rw [D.tail]
    exact hi.nn

/-- Number of unsigned law uses needed to justify any one signed law. -/
def unsignedCost : ℕ → ℕ
  | 0 | 1 | 2 => 1
  | 3 | 4 => 2
  | _ => 3

/-- Independent integer charges on the six kinds of law. -/
def Charged (ε : ℝ) (C : ℕ → ℕ) : Prop :=
  ∀ i t, D.dist (ev u (law i t)) 1 ≤ (C t : ℝ) * ε

include h in
theorem unit_charged : Charged u D ε (fun _ => 1) := by
  intro i t
  simpa only [Nat.cast_one, one_mul] using law_cost u D h i t

theorem unsigned_charged (hl : AllTriples (Laws (D.Near ε)) u) :
    Charged u D ε unsignedCost := by
  intro i t
  have hi := hl i
  obtain ⟨p,n,b⟩ := D.signed_bounds hi
  have cases : ∃ k, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = k + 5 :=
    ⟨t - 5, by omega⟩
  rcases cases with ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    simp only [law, unsignedCost, ev_append, ev_wc, ev_single, letter_flip, letter_pos,
      Nat.cast_one, Nat.cast_ofNat, one_mul]
  · exact hi.ac
  · exact hi.bc
  · rw [D.tail]
    exact hi.ab
  · rw [D.tail_inv]
    exact p
  · rw [D.tail_inv]
    exact n
  · rw [D.tail]
    exact b

/-- Charge for the low six bits that determine the relator index. -/
def stepCost (C : ℕ → ℕ) (t : ℕ) := C (t % 64 % 6)

/-- Total charge for a path, accumulating the steps in the order used by walk. -/
def fare (C : ℕ → ℕ) (code : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => stepCost C (code % 8192) + fare C (code >>> 13) n

theorem unit_fare (code n : ℕ) : fare (fun _ => 1) code n = n := by
  induction n generalizing code with
  | zero => rfl
  | succ n ih => rw [fare, stepCost, ih, Nat.add_comm]

variable {C : ℕ → ℕ} (hc : Charged u D ε C)

include hc in
theorem ins_cost (t : ℕ) : D.dist (ev u (ins t)) 1 ≤ stepCost C t * ε := by
  unfold ins
  dsimp only
  rw [ev_append, D.rotate, ← ev_append, List.take_append_drop]
  split
  · rw [ev_rev, ← inv_one (G := G), D.inv]
    exact hc _ _
  · exact hc _ _

include hc in
theorem move_cost (w : Word) (t : ℕ) :
    D.dist (ev u (move w t)) (ev u w) ≤ stepCost C t * ε := by
  unfold move
  dsimp only
  rw [ev_red, ev_append, ev_append]
  have z (p : ℕ) : ev u w = ev u (w.take p) * 1 * ev u (w.drop p) := by
    rw [mul_one, ← ev_append, List.take_append_drop]
  rw [z (t >>> 10), D.context]
  exact ins_cost u D hc t

include hc in
/-- Every decoded path has error at most the cumulative charge times ε. -/
theorem walk_cost (w : Word) (code n : ℕ) :
    D.dist (ev u (walk w code n)) (ev u w) ≤ (fare C code n : ℝ) * ε := by
  induction n generalizing code with
  | zero => simp [walk, D.refl, fare]
  | succ n ih =>
    rw [walk, fare, Nat.cast_add, add_mul]
    exact (D.tri _ _ _).trans
      (add_le_add (move_cost u D hc _ _) (ih (code >>> 13)))

#print axioms walk_cost
#print axioms unsigned_charged

end MIPStar.Connes.RootSOS
