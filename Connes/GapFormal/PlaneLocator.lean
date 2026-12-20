import Connes.GapFormal.PlanePack

/-! costlines.tex, lem:planes. A nonzero polynomial vanishing at the error set. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Plane
open Wire Finset Polynomial Polynomial.Bivariate
open scoped Classical Polynomial
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] {a b d m n : ℕ}


/-- Bound the first degree of a difference (lem:planes). -/
lemma dx_sub (p q : F[X][Y]) : dx (p-q) ≤ max (dx p) (dx q) := by
  rw [dx,map_sub]
  exact natDegree_sub_le _ _

/-- Bound the second degree of a difference (lem:planes). -/
lemma dy_sub (p q : F[X][Y]) : dy (p-q) ≤ max (dy p) (dy q) :=
  natDegree_sub_le _ _

variable [Fintype F]

/-- Count the rectangular coefficient tables over a finite field (lem:planes). -/
lemma table_card (F : Type) [Fintype F] (n m : ℕ) :
    Fintype.card (Table F n m) = Fintype.card F ^ (n*m) := by
  simp only [Table,Fintype.card_fun,Fintype.card_fin,pow_mul]

/-- One homogeneous linear condition per bad grid cell (lem:planes). -/
theorem locator (S : Finset (F × F)) (h : #S < (a+1)*(b+1)) :
    ∃ U : F[X][Y], U ≠ 0 ∧ dx U ≤ a ∧ dy U ≤ b ∧
      ∀ z ∈ S, (row U z.2).eval z.1 = 0 := by
  let f : Table F (a+1) (b+1) → S → F := fun v i => (row (block v) i.val.2).eval i.val.1
  have i : Fintype.card (S → F) < Fintype.card (Table F (a+1) (b+1)) := by
    rw [table_card,Fintype.card_fun,Fintype.card_coe]
    exact pow_lt_pow_right₀ (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance) h
  obtain ⟨v,w,k,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f i
  refine ⟨block v-block w,sub_ne_zero.mpr (block_inj.ne k),?_,?_,?_⟩
  · exact (dx_sub _ _).trans (max_le (Nat.le_of_lt_succ (block_x v (by omega)))
      (Nat.le_of_lt_succ (block_x w (by omega))))
  · exact (dy_sub _ _).trans (max_le (Nat.le_of_lt_succ (block_y v (by omega)))
      (Nat.le_of_lt_succ (block_y w (by omega))))
  · intro z hz
    rw [row,eval_sub,eval_sub,sub_eq_zero]
    exact congrFun e ⟨z,hz⟩

#print axioms locator
end MIPStar.GapFormal.ScalePrice.Plane
