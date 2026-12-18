module

public import Connes.FiniteGrouping

@[expose] public section
/-! WIRE §1. A finite list of implications with overlapping question pairs.
Each pair receives one unit of weight. We keep the conjunction of all
its constraints and remove pairs on which nobody can lose. -/
namespace MIPStar.Connes

structure Rule (a b : ℕ) (X Y : Type) where
  x : X
  y : Y
  accept : Fin a → Fin b → Bool

namespace Rule
variable {n m a b : ℕ} {X Y : Type}

def relevant (r : Rule a b X Y) : Bool :=
  ! (List.finRange a).all fun i => (List.finRange b).all fun j => r.accept i j

theorem relevant_of_bad {r : Rule a b X Y} {i : Fin a} {j : Fin b}
    (h : r.accept i j = false) : r.relevant = true := by
  rw [relevant,Bool.not_eq_true',Bool.eq_false_iff]
  intro t
  have k := List.all_eq_true.mp (List.all_eq_true.mp t i (by simp)) j (by simp)
  rw [h] at k
  contradiction

variable [DecidableEq X] [DecidableEq Y] (f : X ≃ Fin n) (g : Y ≃ Fin m)
  (L : List (Rule a b X Y))

def asks (r : Rule a b X Y) := (r.x,r.y)

/-- The list of actual comparisons as a compiled finite specification. -/
def spec : FiniteSpec n m a b X Y where
  x := f
  y := g
  pairs := ((L.filter relevant).map asks).dedup
  test x y i j := L.all fun r =>
    if r.x = x ∧ r.y = y then r.accept i j else true

theorem mass : (spec f g L).pairs.length ≤ L.length := by
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem fails {r : Rule a b X Y} (t : r ∈ L) {i : Fin a} {j : Fin b}
    (e : r.accept i j = false) :
    (r.x,r.y) ∈ (spec f g L).pairs ∧ (spec f g L).test r.x r.y i j = false := by
  constructor
  · exact List.mem_dedup.mpr (List.mem_map.mpr
      ⟨r,List.mem_filter.mpr ⟨t,relevant_of_bad e⟩,rfl⟩)
  · rw [Bool.eq_false_iff]
    intro k
    have h := List.all_eq_true.mp k r t
    simp [e] at h

theorem some_failure {x : X} {y : Y} {i : Fin a} {j : Fin b}
    (h : (spec f g L).test x y i j = false) :
    ∃ r ∈ L, r.x = x ∧ r.y = y ∧ r.accept i j = false := by
  by_contra t
  apply Bool.eq_false_iff.mp h
  apply List.all_eq_true.mpr
  intro r u
  split
  next e =>
    by_contra k
    exact t ⟨r,u,e.1,e.2,Bool.eq_false_iff.mpr k⟩
  next => rfl

variable {H I J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype I] [Fintype J]

/-- Perfect commuting play from a proof for each separate rule. -/
theorem perfect (S : CoStrategy X Y I J H) (u : X → I → Fin a) (v : Y → J → Fin b)
    (p : 0 < (spec f g L).pairs.length)
    (h : ∀ r ∈ L, ∀ i j, r.accept (u r.x i) (v r.y j) = false →
      S.alice r.x i (S.bob r.y j S.ψ) = 0) :
    (spec f g L).game.coValue = 1 := by
  apply (spec f g L).group_perfect S u v p
  intro x y i j e
  obtain ⟨r,t,rfl,rfl,k⟩ := some_failure f g L e
  exact h r t i j k

#print axioms perfect
#print axioms fails

end Rule
end MIPStar.Connes
