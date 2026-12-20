import Connes.LowerBd.Moments

/-!
# A single reply in the sign experiment

All estimates are in the seminorm of a Bob effect T. The coordinate that
fails is chosen separately for each reply, not globally.
-/

namespace MIPStar.LowerBd.Four
noncomputable section
open Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : Family H} {T : H →L[ℂ] H}

/-- What is needed of a Bob effect. -/
structure Local (A : Family H) (T : H →L[ℂ] H) : Prop where
  pos : T.IsPositive
  good : ∀ s i, Good T (obs A s i)

variable (p : Local A T) (s : Signs) (i : Fin 4) (u : H)
include p

theorem Local.tail_symm (v : H) :
    bil T (tail A s i u) v = bil T u (tail A s i v) := by
  rw [bil_symm p.pos]
  unfold tail
  rw [← bil_finset, ← bil_finset]
  apply sum_congr rfl
  intro j _
  rw [bil_symm p.pos v, (p.good s j).symm]

theorem Local.triple :
    ∑ j ∈ rest i, sq T (obs A s j u) ≤ 3 * sq T u := by
  have h := sum_le_sum (s := rest i) fun j _ => (p.good s j).contract u
  rw [sum_const, rest_size, nsmul_eq_mul, Nat.cast_ofNat] at h
  exact h

theorem Local.plus_tail : sq T (u + tail A s i u) ≤ 16 * sq T u := by
  apply (plus_three p.pos (rest_size i) u (fun j => obs A s j u)).trans
  linarith only [p.triple s i u]

theorem Local.triple_tail : sq T ((3 : ℂ) • u + tail A s i u) ≤ 36 * sq T u := by
  have h := (sum_three p.pos (rest_size i) (fun j => obs A s j u))
  change sq T (tail A s i u) ≤ _ at h
  have he : sq T ((3 : ℂ) • u) = 9 * sq T u := by
    simpa only [Complex.ofReal_ofNat, show (3:ℝ)^2 = 9 by norm_num] using sq_smul T u 3
  apply (sq_two p.pos _ _).trans
  linarith only [h, he, p.triple s i u]

/-- Testing the residual against the state detects precisely the off-diagonal terms. -/
theorem Local.detect :
    bil T u (residual A s u) = sq T (full A s u) - ∑ j, sq T (obs A s j u) := by
  have h (j : Fin 4) : bil T u (tail A s j (obs A s j u)) =
      bil T (full A s u) (obs A s j u) - sq T (obs A s j u) := by
    rw [← p.tail_symm, full_eq A s j, bil_symm p.pos (_+_), bil_add,
      bil_symm p.pos (obs A s j u) (tail A s j u)]
    exact (add_sub_cancel_right _ _).symm
  rw [residual_eq, ← bil_sum]
  simp only [h, sum_sub_distrib, bil_sum]
  rfl

theorem Local.detect_flip :
    bil T u (residual A s u) - bil T u (residual A (toggle i s) u) =
      4 * bil T (tail A s i u) (obs A s i u) := by
  have e (j : Fin 4) : sq T (obs A (toggle i s) j u) = sq T (obs A s j u) := by
    by_cases he : j = i
    · rw [he, obs_toggle, ContinuousLinearMap.neg_apply, sq_neg]
    · rw [obs_same A s he]
  rw [p.detect, p.detect, full_eq A s i, full_toggle, sq_add p.pos, sq_sub p.pos]
  simp only [e]
  ring

/-- Identity used to amplify the residual to a contradiction. -/
theorem Local.detector :
    bil T u (u + full A s u) =
      bil T (u + tail A s i u) (u + obs A s i u) +
      (bil T u (residual A (toggle i s) u) - bil T u (residual A s u))/4 := by
  have h := p.detect_flip s i u
  rw [full_eq A s i, bil_add, bil_add, bil_symm p.pos (_ + _) (_ + _),
    bil_add T _ u (tail A s i u), bil_symm p.pos (_ + _) u, bil_add,
    bil_symm p.pos (_ + _) (tail A s i u), bil_add, bil_symm p.pos (tail A s i u) u]
  linarith only [h]

theorem Local.lower :
    bil T u (u + full A s u) ≤
      sq T u/2 + 16 * sq T (u + obs A s i u) +
      (sq T (residual A (toggle i s) u) + sq T (residual A s u))/8 := by
  rw [p.detector s i]
  linarith only [young p.pos (u + tail A s i u) (u + obs A s i u) 32,
    p.plus_tail s i u, young p.pos u (residual A (toggle i s) u) 1,
    young p.pos u (residual A s u) (-1)]

theorem Local.lower_all :
    bil T u (u + full A s u) ≤
      sq T u/2 + 16 * sq T (u + obs A s i u) +
      ((∑ j, sq T (residual A (toggle j s) u)) + sq T (residual A s u))/8 := by
  have h := single_le_sum (s := univ) (f := fun j => sq T (residual A (toggle j s) u))
    (fun j _ => sq_pos p.pos _) (mem_univ i)
  linarith only [h, p.lower s i u]

/-- One failed position also bounds the squared residual from above. -/
theorem Local.upper :
    sq T (residual A s u) / 4 ≤
      (∑ j, sq T (part A s j u)) - sq T (mainVec A s u) +
      (1/320) * sq T (mainVec A s u) + 11556 * sq T (u + obs A s i u) := by
  have h := plus_three p.pos (rest_size i) (mainVec A s u - part A s i u)
    (fun j => -part A s j u)
  have e : mainVec A s u - part A s i u + ∑ j ∈ rest i, -part A s j u =
      residual A s u := by
    rw [residual, split (fun j => part A s j u) i, sum_neg_distrib]
    abel
  rw [e] at h
  simp only [sq_neg] at h
  have k := compare p.pos (mainVec A s u) (part A s i u)
  have w := p.triple_tail s i (u + obs A s i u)
  rw [← main_sub_part] at w
  rw [split (fun j => sq T (part A s j u)) i]
  linarith only [h, k, w]

end
end MIPStar.LowerBd.Four
