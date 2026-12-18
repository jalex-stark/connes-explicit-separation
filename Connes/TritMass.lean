module

public import Connes.TritGame

@[expose] public section
/-! TRIT §4. The question cost is linear in the original test count
and number of Bob questions. Filtering can only reduce the mass. -/
namespace MIPStar.Connes.Trit

open Square
variable {n m : ℕ}

theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (w : ℕ)
    (h : ∀ a, (f a).length ≤ w) : (l.flatMap f).length ≤ l.length * w := by
  induction l with
  | nil => simp
  | cons a l t =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul,add_comm]
    exact Nat.add_le_add t (h a)

theorem mass (c : Board n m) :
    (spec c).pairs.length ≤ c.samples.length * 8 + m * 6 := by
  change (original c ++ calibration c).length ≤ _
  rw [List.length_append]
  apply Nat.add_le_add
  · apply flat_bound
    intro xy
    trans (List.finRange 2).length * 4
    · apply flat_bound
      intro p
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp
  · trans (List.finRange m).length * 6
    · apply flat_bound
      intro y
      trans (List.finRange 2).length * 3
      · apply flat_bound
        intro p
        exact le_rfl
      · simp
    · simp

#print axioms mass

end MIPStar.Connes.Trit
