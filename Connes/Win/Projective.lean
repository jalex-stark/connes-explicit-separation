import Connes.Win.Main

/-! SQUARES.md §2, projectivity of the perfectly winning commuting strategy. -/
namespace MIPStar.Connes.Win

open ContinuousLinearMap Finset
noncomputable section

variable {G : Type} [Group G]

/-- Squared length of an unnormalized real column. -/
def lengthSq (x : Fin 4 → ℤ) : ℤ :=
  x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3

theorem alice_length : ∀ r a, lengthSq (alice r a) = size r := by decide

theorem edge_length : ∀ m p b, lengthSq (edgeVec m p b) = 2 := by decide

theorem column_norm (s : Face) (v : Fin 4 → G) (x : Fin 4 → ℤ) (u : K G) :
    adjoint (column s v x) (column s v x u) = (lengthSq x : ℂ) • u := by
  suffices h : (adjoint (column s v x)).comp (column s v x) =
      (lengthSq x : ℂ) • (1 : K G →L[ℂ] K G) from
    congrArg (fun T => T u) h
  apply e_op_ext
  rintro ⟨k,g⟩
  simp only [comp_apply, column_apply, map_sum, map_smul, column_adjoint,
    inv_mul_cancel_left, smul_smul, ← Finset.sum_smul, ContinuousLinearMap.smul_apply, one_apply]
  rw [Fin.sum_univ_four]
  simp only [lengthSq, Int.cast_add, Int.cast_mul]

/-- Every constructed effect is projective. -/
theorem projective (s : Face) (v : Fin 4 → G) (x : Fin 4 → ℤ) {n : ℤ}
    (hn : 0 < n) (hx : lengthSq x = n) :
    IsStarProjection (effect s v n x) := by
  refine ⟨?_, (effect_pos s v hn x).isSelfAdjoint⟩
  change effect s v n x * effect s v n x = effect s v n x
  have ht : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  apply ContinuousLinearMap.ext
  intro u
  simp only [mul_apply, effect, ContinuousLinearMap.smul_apply, comp_apply, map_smul,
    column_norm, hx, smul_smul, inv_mul_cancel₀ ht, mul_one]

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
