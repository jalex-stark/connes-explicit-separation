module

public import Connes.TritGame

@[expose] public section
/-! TRIT §2. A pair of opposite slots fixes the parity of the chosen
split on each calibrated physical side, even in different boxes. -/
namespace MIPStar.Connes.Trit

open Square Win
variable {n m : ℕ} {c : Board n m} {x : Fin n} {y : Fin m} {p : K}

/-- For a fixed side, one yes answer determines the first bit of the row. -/
structure Fixed (c : Board n m) (x : Fin n) (p : K) (y : Fin m) : Prop where
  offered : y ∈ c.choices x
  color : c.color y = key c x
  fixed : ∀ b, side (c.col y) b = p → ∃ k, ∀ a, c.check x y a b = true →
    split (key c x) a = k

theorem choose_box (h : covered c = true) (x : Fin n) (p : K) : ∃ y, Fixed c x p y := by
  cases e : c.row x with
  | some i =>
    have t : key c x = 0 := by simp [key,e]
    refine ⟨c.Y 0,?_,by rw [c.colorY,t],?_⟩
    · simp only [Board.choices,e]
      split <;> simp
    · intro b _
      refine ⟨bit (colsign b 0 i),?_⟩
      intro a w
      simp only [Board.check,e,c.colY,beq_iff_eq] at w
      rw [t,split,w]
  | none =>
    have a := List.all_eq_true.mp h x (by simp)
    simp only [e,Option.isSome_none,Bool.false_or] at a
    have b := List.all_eq_true.mp a p (by fin_cases p <;> simp)
    cases u : c.slot x (key c x) p with
    | none =>
      simp [u] at b
    | some z =>
      obtain ⟨y,f⟩ := z
      simp only [u,beq_iff_eq] at b
      refine ⟨y,?_,b,?_⟩
      · have k : y ∈ c.one x (key c x) p := by simp [Board.one,u]
        simp only [Board.choices,e,Board.boxes,List.mem_dedup,List.mem_append]
        generalize key c x = t at k
        fin_cases t <;> fin_cases p <;> tauto
      · intro v g
        refine ⟨bit (sign v 1 ^^ f),?_⟩
        intro i r
        simp only [Board.check,e,b,g,u,decide_eq_true_eq,ne_eq,not_true_eq_false,
          false_or] at r
        rw [split,← r,show ∀ u v : Bool, (u ^^ v ^^ v) = u by decide]

theorem Fixed.exclusive (h : Fixed c x p y) (b : I) (e : side (c.col y) b = p) :
    (extend c x 0 y b 2 = false ∧ ∀ i, extend c x 1 y b (slot i) = false) ∨
    (extend c x 1 y b 2 = false ∧ ∀ i, extend c x 0 y b (slot i) = false) := by
  obtain ⟨k,f⟩ := h.fixed b e
  have z : extend c x k y b 2 = false := by
    rw [Bool.eq_false_iff]
    intro t
    obtain ⟨a,r,g⟩ := (extend_iff c _ _ _ _ _).mp t
    exact (answer_null _ _ _).mp r (f _ g)
  have w : ∀ i, extend c x (opp k) y b (slot i) = false := by
    intro i
    rw [Bool.eq_false_iff]
    intro t
    obtain ⟨a,r,g⟩ := (extend_iff c _ _ _ _ _).mp t
    have v := f a g
    rw [← (answer_slot _ _ _ _).mp r,split_label] at v
    exact diff k v
  fin_cases k
  · exact Or.inl ⟨z,w⟩
  · exact Or.inr ⟨z,w⟩

theorem extend_bad {b a : I} (e : c.check x y a b = false) :
    extend c x (split (key c x) a) y b (answer (key c x) (split (key c x) a) a) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨u,v,g⟩ := (extend_iff _ _ _ _ _ _).mp h
  obtain ⟨p,i,t⟩ := label_onto (key c x) a
  have k := (answer_slot _ _ _ _).mpr t
  rw [← t,split_label,t,k] at v
  have z := (answer_slot _ _ _ _).mp v
  rw [← z,t,e] at g
  contradiction

#print axioms choose_box
#print axioms Fixed.exclusive
#print axioms extend_bad

end MIPStar.Connes.Trit
