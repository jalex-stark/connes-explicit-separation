module

public import Connes.Binary.Graph
public import Connes.Binary.Incidence

@[expose] public section
/-! A losing binary outcome gives two implications. The literal set is
a disjoint union, so questions are neither shared nor synchronized. -/
namespace MIPStar.Connes.Binary

open Relation

/-- Every question of either prover has two complementary literals. -/
abbrev Literal (X Y : Type*) := (X × Fin 2) ⊕ (Y × Fin 2)

/-- The other answer to the same question. -/
def other : Fin 2 → Fin 2 := ![1,0]

theorem other_other : ∀ a, other (other a) = a := by decide

theorem other_ne : ∀ a, other a ≠ a := by decide

variable {X Y : Type*}

/-- Negating a literal keeps the prover and the question. -/
def bar : Literal X Y → Literal X Y
  | .inl (x,a) => .inl (x,other a)
  | .inr (y,b) => .inr (y,other b)

theorem bar_bar (i : Literal X Y) : bar (bar i) = i := by
  rcases i with ⟨x,a⟩ | ⟨y,b⟩ <;> simp only [bar,other_other]

theorem bar_ne (i : Literal X Y) : bar i ≠ i := by
  rcases i with ⟨x,a⟩ | ⟨y,b⟩ <;> simp [bar,other_ne]

variable [Fintype X] [Fintype Y] {G : Game X Y (Fin 2) (Fin 2)}

/-- If a joint answer is forbidden, either component forces the other's negation. -/
inductive Edge (G : Game X Y (Fin 2) (Fin 2)) : Literal X Y → Literal X Y → Prop
  | left {x y a b} : Forbidden G x y a b → Edge G (.inl (x,a)) (.inr (y,other b))
  | right {x y a b} : Forbidden G x y a b → Edge G (.inr (y,b)) (.inl (x,other a))

theorem Edge.reverse {i j} (h : Edge G i j) : Edge G (bar j) (bar i) := by
  cases h with
  | left h => simpa only [bar,other_other] using Edge.right h
  | right h => simpa only [bar,other_other] using Edge.left h

/-- When no deterministic strategy wins, some literal and its complement
force each other through directed paths. -/
theorem conflict (ht : G.total ≠ 0) (hn : ¬ Perfect G) :
    ∃ i, ReflTransGen (Edge G) i (bar i) ∧ ReflTransGen (Edge G) (bar i) i := by
  by_contra! h
  have good (i : Literal X Y) :
      ¬ (ReflTransGen (Edge G) i (bar i) ∧ ReflTransGen (Edge G) (bar i) i) :=
    fun k => h i k.1 k.2
  obtain ⟨t,hb,he⟩ := assignment bar bar_bar Edge.reverse good
  have hl (x : X) : ∃ a, t (.inl (x,a)) := by
    by_cases u : t (.inl (x,0))
    · exact ⟨0,u⟩
    · exact ⟨other 0,(hb (.inl (x,0))).mpr u⟩
  have hr (y : Y) : ∃ b, t (.inr (y,b)) := by
    by_cases u : t (.inr (y,0))
    · exact ⟨0,u⟩
    · exact ⟨other 0,(hb (.inr (y,0))).mpr u⟩
  choose f hf using hl
  choose g hg using hr
  refine hn (perfect_of_avoids ht f g ?_)
  intro x y e
  exact (hb (.inr (y,g y))).mp (he (.left e) (hf x)) (hg y)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The charge incident to a literal. Each lost event is counted at both endpoints. -/
noncomputable def loss (G : Game X Y (Fin 2) (Fin 2))
    (S : CoStrategy X Y (Fin 2) (Fin 2) H) : Literal X Y → ℝ
  | .inl (x,a) => incident G S.corr x a
  | .inr (y,b) => incident (swap G) (exchange S).corr y b

theorem loss_nonneg (G : Game X Y (Fin 2) (Fin 2))
    (S : CoStrategy X Y (Fin 2) (Fin 2) H) (i) : 0 ≤ loss G S i := by
  rcases i with ⟨x,a⟩ | ⟨y,b⟩
  · exact incident_nonneg G S.corr_isProb x a
  · exact incident_nonneg (swap G) (exchange S).corr_isProb y b

theorem loss_total (G : Game X Y (Fin 2) (Fin 2))
    (S : CoStrategy X Y (Fin 2) (Fin 2) H) :
    ∑ i, loss G S i ≤ 2 * (1 - G.winProb S.corr) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,two_mul]
  apply add_le_add (incident_total G S.corr_isProb)
  rw [← swap_score]
  exact incident_total (swap G) (exchange S).corr_isProb

#print axioms conflict
#print axioms loss_total

end MIPStar.Connes.Binary
