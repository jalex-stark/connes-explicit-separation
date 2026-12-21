import Connes.Win.Projective

/-! Declarations formerly in `Connes.Win.Projective` that no main theorem uses. -/

/-! SQUARES.md §2, projectivity of the perfectly winning commuting strategy. -/
namespace MIPStar.Connes.Win

open ContinuousLinearMap Finset
noncomputable section

variable {G : Type} [Group G]

/-- The strategy uses projection-valued measurements on both sides. -/
theorem strategy_projective {A B : Type} (j : G) (hne : j ≠ 1)
    (ra : A → Option (Fin 3)) (gate : A → Fin 4 → G) (cb : B → Option (Fin 3))
    (color : B → Fin 3) (box : B → Fin 2 → G) :
    (∀ x a, IsStarProjection ((strategy j hne ra gate cb color box).alice x a)) ∧
    (∀ y b, IsStarProjection ((strategy j hne ra gate cb color box).bob y b)) := by
  refine ⟨fun x a => projective .L _ _ (alice_complete _).pos (alice_length _ _),?_⟩
  intro y b
  exact projective .R _ _ (by decide : (0 : ℤ) < 2) (edge_length _ _ _)

#print axioms strategy_projective

end
end MIPStar.Connes.Win
