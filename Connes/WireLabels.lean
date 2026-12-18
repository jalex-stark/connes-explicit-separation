module

public import Connes.TritGame

@[expose] public section
/-! WIRE §1. Read a matching sign directly with a binary query.
An occurrence on an edge is tested separately by a three-outcome question
for the side. The proof for finite strategies may use *any* identification
of the binary queries. -/
namespace MIPStar.Connes.Wire

open Square Win Trit
variable {n m w : ℕ} (c : Board n m)

/-- An address and a chosen occurrence representing it. -/
structure Plan (n w : ℕ) where
  addr : Fin n → J → Fin w
  rep : Fin w → Fin n × J

def live (x : Fin n) (j : J) : Bool :=
  (j == key c x) || (c.row x).isSome || (c.slot x j 0).isSome || (c.slot x j 1).isSome

theorem key_live (x : Fin n) : live c x (key c x) = true := by simp [live]

theorem check_live (x : Fin n) (y : Fin m) (a b : I) (e : c.check x y a b = false) :
    live c x (c.color y) = true := by
  cases r : c.row x with
  | some i => simp [live,r]
  | none =>
    simp only [Board.check,r] at e
    cases t : c.slot x (c.color y) (side (c.col y) b) with
    | none => simp [t] at e
    | some u =>
      generalize side (c.col y) b = p at t
      rcases (show ∀ p : K, p = 0 ∨ p = 1 by decide) p with rfl|rfl <;> simp [live,t]

/-- The physical-side query is exactly the corresponding first-row sign,
with column 1 reversed. -/
def phase (j : J) (p : K) : K := if j = 1 then opp p else p

theorem phase_perm : ∀ j p q, phase j p = phase j q ↔ p = q := by decide
theorem physical : ∀ j b, phase j (side (some j) b) = Trit.bit (colsign b j 0) := by decide

def idx (a : J) : K := if a = 0 then 0 else 1

theorem slot_idx : ∀ a, a ≠ 2 → slot (idx a) = a := by decide
theorem idx_slot : ∀ i, idx (slot i) = i := by decide

def row_ok (k : J) (p : K) (j : J) (a : J) (r : K) : Bool :=
  if a = 2 then decide (j ≠ k ∨ r ≠ p) else split j (label k p (idx a)) == r

theorem keep (k : J) (p : K) (j : J) (i : I) :
    row_ok k p j (answer k p i) (split j i) = true := by
  by_cases e : answer k p i = 2
  · rw [row_ok,ite_eq_left e,decide_eq_true_eq]
    by_cases h : j = k
    · subst j
      exact Or.inr ((answer_null _ _ _).mp e)
    · exact Or.inl h
  · have t := (answer_slot k p i _).mp (slot_idx _ e).symm
    simp [row_ok,e,t]

theorem require_slot (k : J) (p : K) (j : J) (i r : K) :
    row_ok k p j (slot i) r = true ↔ split j (label k p i) = r := by
  have h : slot i ≠ 2 := (show ∀ i, slot i ≠ 2 by decide) i
  simp [row_ok,h,idx_slot]

theorem require_key : ∀ k p a r, row_ok k p k a r = true → (r = p ↔ a ≠ 2) := by decide

theorem keep_check (x : Fin n) (y : Fin m) (a b t : I)
    (h : split (c.color y) a = split (c.color y) t) :
    c.check x y a b = c.check x y t b := by
  have hp (j : J) (p : K) (u v : I) (e : split j u = split j v) :
      decide (gray u = (ends j p).1 ∨ gray u = (ends j p).2) =
        decide (gray v = (ends j p).1 ∨ gray v = (ends j p).2) := by
    exact (show ∀ j p u v, split j u = split j v →
      decide (gray u = (ends j p).1 ∨ gray u = (ends j p).2) =
        decide (gray v = (ends j p).1 ∨ gray v = (ends j p).2) by decide) j p u v e
  have hs : sign a (c.color y) = sign t (c.color y) :=
    (show ∀ j u v, split j u = split j v → sign u j = sign v j by decide) _ _ _ h
  cases r : c.row x with
  | none => simp only [Board.check,r,hs]
  | some i =>
    cases s : c.col y with
    | some j =>
      rw [c.matchCol y j s] at hs
      simp only [Board.check,r,s,hs]
    | none =>
      simp only [Board.check,r,s]
      by_cases e : i = 0
      · subst i
        simp only [ne_eq,not_true_eq_false,false_or]
        exact hp _ _ _ _ h
      · simp [e]

def pair_ok (x : Fin n) (y : Fin m) (p : K) (a : J) (r : K) : Bool :=
  (a == 2) || c.check x y (label (c.color y) r 0) (box (c.col y) p (idx a))

theorem pair_at (x : Fin n) (y : Fin m) (p i : K) (a : I) :
    pair_ok c x y p (slot i) (split (c.color y) a) = c.check x y a (box (c.col y) p i) := by
  have h : slot i ≠ 2 := (show ∀ i, slot i ≠ 2 by decide) i
  simp only [pair_ok,beq_eq_false_iff_ne.mpr h,Bool.false_or,idx_slot]
  exact keep_check c x y _ _ _ (split_label _ _ _)

#print axioms keep
#print axioms pair_at

end MIPStar.Connes.Wire
