import Connes.LowerBd.Signs

/-!
# Second moments of the sign experiment
-/

namespace MIPStar.LowerBd.Four
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (A : Family H)

/-- Cross terms vanish whenever flipping the coordinate fixes the other vectors. -/
theorem cross_zero (i : Fin 4) (f g : Signs → H)
    (hf : ∀ s, f (toggle i s) = f s) (hg : ∀ s, g (toggle i s) = g s) :
    ∑ s, bil 1 (f s) (obs A s i (g s)) = 0 := by
  apply cancel_sign i
  intro s
  rw [hf, hg, obs_toggle, ContinuousLinearMap.neg_apply, bil_neg]

/-- Parseval for a constant plus a sum of independently signed terms, with
the coefficient vector allowed to depend on all remaining signs. -/
theorem sign_energy (J : Finset (Fin 4)) (u : Signs → H)
    (hu : ∀ i ∈ J, ∀ s, u (toggle i s) = u s) :
    ∑ s, sq 1 (u s + ∑ i ∈ J, obs A s i (u s)) =
      (∑ s, sq 1 (u s)) + ∑ i ∈ J, ∑ s, sq 1 (obs A s i (u s)) := by
  induction J using Finset.induction_on with
  | empty => simp only [sum_empty, add_zero]
  | @insert i J hi ih =>
    have hu' := hu i (mem_insert_self _ _)
    specialize ih (fun j hj => hu j (mem_insert_of_mem hj))
    let f (s : Signs) := u s + ∑ j ∈ J, obs A s j (u s)
    have hf (s : Signs) : f (toggle i s) = f s := by
      simp only [f, hu']
      congr 1
      apply sum_congr rfl
      intro j hj
      exact congrArg (fun T : H →L[ℂ] H => T (u s))
        (obs_same A s (show j ≠ i from fun h => hi (h ▸ hj)))
    have e (s : Signs) : u s + ∑ j ∈ insert i J, obs A s j (u s) =
        f s + obs A s i (u s) := by
      rw [sum_insert hi, add_comm (obs A s i (u s)), ← add_assoc]
    simp only [e]
    simp only [sq_add positive_one, sum_add_distrib, ← mul_sum,
      cross_zero A i f u hf hu', mul_zero, add_zero, sum_insert hi]
    change ∑ s, sq 1 (f s) = _ at ih
    rw [ih]
    ring

theorem sign_bound (J : Finset (Fin 4)) (u : Signs → H)
    (hu : ∀ i ∈ J, ∀ s, u (toggle i s) = u s) :
    ∑ s, sq 1 (u s + ∑ i ∈ J, obs A s i (u s)) ≤
      (J.card + (1 : ℝ)) * ∑ s, sq 1 (u s) := by
  rw [sign_energy A J u hu, add_mul, one_mul, add_comm (_ * _)]
  apply add_le_add le_rfl
  have h := sum_le_sum (s := J) fun i _ => sum_le_sum (s := univ) fun s _ =>
    (obs_good A s i).contract (u s)
  simpa only [sum_const, nsmul_eq_mul] using h

theorem avg_cross (i : Fin 4) (u : H) : ∑ s, bil 1 u (obs A s i u) = 0 :=
  cross_zero A i (fun _ => u) (fun _ => u) (fun _ => rfl) (fun _ => rfl)

theorem avg_linear (u : H) : ∑ s, bil 1 u (full A s u) = 0 := by
  simp only [full, ← bil_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => avg_cross A i u

theorem avg_full (u : H) :
    ∑ s, sq 1 (full A s u) = ∑ i, ∑ s, sq 1 (obs A s i u) := by
  have h := sign_energy A univ (fun _ => u) (fun _ _ _ => rfl)
  change ∑ s, sq 1 (u + full A s u) = _ at h
  simp only [sq_add positive_one, sum_add_distrib, ← mul_sum,
    avg_linear, mul_zero, add_zero] at h
  exact add_left_cancel h

theorem avg_shift (u : H) (i : Fin 4) :
    ∑ s, sq 1 (u - obs A s i u) =
    (∑ _ : Signs, sq 1 u) + ∑ s, sq 1 (obs A s i u) := by
  simp only [sq_sub positive_one, sum_sub_distrib, sum_add_distrib, ← mul_sum, avg_cross,
    mul_zero, sub_zero]

theorem avg_part (u : H) (i : Fin 4) :
    ∑ s, sq 1 (part A s i u) ≤ 4 * ((∑ _ : Signs, sq 1 u) + ∑ s, sq 1 (obs A s i u)) := by
  rw [← avg_shift]
  have h := sign_bound A (rest i) (fun s => u - obs A s i u) (by
    intro j hj s
    dsimp only
    rw [obs_same A s (fun e => (mem_erase.mp hj).1 e.symm)])
  rw [rest_size, show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num] at h
  exact h

theorem main_sq (s : Signs) (u : H) :
    sq 1 (mainVec A s u) = 16 * sq 1 u + 4 * sq 1 (full A s u) +
      16 * bil 1 u (full A s u) := by
  change sq 1 (((4 : ℝ) : ℂ) • u + ((2 : ℝ) : ℂ) • full A s u) = _
  rw [sq_add positive_one, sq_smul, sq_smul, bil_smul, bil_symm positive_one,
    bil_smul, bil_symm positive_one]
  ring

theorem avg_main (u : H) :
    ∑ s, sq 1 (mainVec A s u) =
    16 * (∑ _ : Signs, sq 1 u) + 4 * (∑ i, ∑ s, sq 1 (obs A s i u)) := by
  simp only [main_sq, sum_add_distrib, ← mul_sum, avg_linear, mul_zero, add_zero, avg_full]

/-- The total averaged energy of the four parts does not exceed that of the main vector. -/
theorem parts_le (u : H) :
    ∑ s, ∑ i, sq 1 (part A s i u) ≤ ∑ s, sq 1 (mainVec A s u) := by
  rw [avg_main, sum_comm]
  apply (sum_le_sum fun i _ => avg_part A u i).trans
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

/-- Uniform upper bound on the main energy. -/
theorem main_le (u : H) :
    ∑ s, sq 1 (mainVec A s u) ≤ 32 * (∑ _ : Signs, sq 1 u) := by
  rw [avg_main]
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun s _ =>
    (obs_good A s i).contract u
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [Nat.cast_ofNat] at h
  linarith only [h]

end
end MIPStar.LowerBd.Four
