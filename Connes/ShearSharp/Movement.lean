module

public import Connes.RootSOS.HeatBridge

@[expose] public section
/-! Displacement in the normalized Hilbert–Schmidt seminorm. A word of
length n moves a test matrix by at most 5n times the square root of its
six-generator Markov energy. -/

namespace MIPStar.Connes.ShearSharp

open RootSOS Microstate ConnesRound ConnesALT ThomGame.Analysis Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ}

def step (X : CMatrix d) (a : UnitaryMatrix d) : ℝ := hs (X - ad X a)

theorem step_nonneg (X : CMatrix d) (a : UnitaryMatrix d) : 0 ≤ step X a :=
  hs_nonneg _

theorem step_one (X : CMatrix d) : step X 1 = 0 := by
  simp [step, ad_one, hs, q, tr_zero]

theorem step_inv (X : CMatrix d) (a : UnitaryMatrix d) : step X a⁻¹ = step X a := by
  unfold step hs
  rw [← ad_q (X - ad X a⁻¹) a, ad_sub, ← ad_mul, mul_inv_cancel, ad_one, q_symm]

theorem step_mul (X : CMatrix d) (a b : UnitaryMatrix d) :
    step X (a * b) ≤ step X a + step X b := by
  unfold step
  refine (hs_tri _ (ad X a) _).trans_eq ?_
  unfold hs
  rw [ad_mul, ← ad_sub, ad_q]

theorem step_lip (X : CMatrix d) (hX : matrixOpNorm X ≤ 1) (a b : UnitaryMatrix d) :
    |step X a - step X b| ≤ 2 * (uCost d).dist a b := by
  have ht := ad_lip X hX a b
  have hl := hs_tri X (ad X a) (ad X b)
  have hr := hs_tri X (ad X b) (ad X a)
  rw [hs_eq (ad X b) (ad X a)] at hr
  change |hs (X - ad X a) - hs (X - ad X b)| ≤ 2 * hs (a.val - b.val)
  exact abs_le.mpr ⟨by linarith only [ht, hl], by linarith only [ht, hr]⟩

theorem step_coefficient (X : CMatrix d) (a : UnitaryMatrix d) :
    q X - (step X a)^2 / 2 = pair (ad X 1) (ad X a) := by
  rw [step, hs_sq, q_expand, ad_q, ad_one, pair_eq]
  ring

theorem step_of_generator (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d) (i : Fin 6) :
    step X (U i) ≤ 5 * Real.sqrt (matrixCoordinateEnergy U X) := by
  have hp := matrixCoordinateEnergy_nonneg U X
  apply le_of_sq_le_sq _ (by positivity)
  have ht := ad_bracket X (U i)
  rw [ad_one] at ht
  rw [step, hs_sq, q_symm, ht, mul_pow, Real.sq_sqrt hp]
  have he : (∑ j, q (bracket (U j).val X)) = 24 * matrixCoordinateEnergy U X := by
    simp only [port_energy, energy, Nat.cast_ofNat]
    ring
  have hu : q (bracket (U i).val X) ≤ ∑ j, q (bracket (U j).val X) :=
    Finset.single_le_sum (f := fun j => q (bracket (U j).val X))
      (fun _ _ => q_pos _) (Finset.mem_univ i)
  linarith only [hu, he, hp]

theorem step_letter (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d) (i : ℕ) :
    step X (letter U i) ≤ 5 * Real.sqrt (matrixCoordinateEnergy U X) := by
  unfold letter
  split
  · exact step_of_generator _ _ _
  split
  · rw [step_inv]
    exact step_of_generator _ _ _
  · rw [step_one]
    positivity

theorem step_word (U : Fin 6 → UnitaryMatrix d) (X : CMatrix d) (w : Word) :
    step X (ev U w) ≤ w.length * (5 * Real.sqrt (matrixCoordinateEnergy U X)) := by
  induction w with
  | nil => simp [ev_nil, step_one]
  | cons i w ih =>
    rw [ev_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact (step_mul _ _ _).trans (add_le_add (step_letter U X i) ih)

#print axioms step_lip
#print axioms step_coefficient
#print axioms step_word

end
end MIPStar.Connes.ShearSharp
