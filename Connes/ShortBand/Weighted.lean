module

public import Connes.ShortBand.Heat

@[expose] public section
/-!
# Repricing the greedy matching

OneMatch prices incorporate a factor of 128 for the long power.
The short radius uses just 9/8 times the original defect. Its
weight and the trace of the discarded vertices are exclusive.
-/
namespace MIPStar.Connes.ShortBand
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

open Terminal (Window)
open QuickMatch (Control)
open OneMatch (price base costs greedy covered)

omit [NeZero m] [DecidableEq I] in
theorem discard {μ : ℝ} {u : I → ℝ} (E : I → CMatrix m)
    (hp : ∀ i, IsStarProjection (E i)) (ht : ∑ i, E i = 1)
    (hc : (∑ i, u i * mass (E i)) ≤ μ) :
    let S := univ.filter (fun i => u i ≤ 1/32)
    (∑ i : S, u i.val * mass (E i.val)) + mass (1 - ∑ i : S, E i.val)/32 ≤ μ := by
  let S := univ.filter (fun i => u i ≤ 1/32)
  have h (i) : (if u i ≤ 1/32 then u i * mass (E i) else 0) +
      (mass (E i)-(if u i ≤ 1/32 then mass (E i) else 0))/32 ≤ u i * mass (E i) := by
    split_ifs with hi
    · simp
    linarith only [mul_le_mul_of_nonneg_right (not_le.mp hi).le (mass_pos (hp i).nonneg)]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← sum_filter,← sum_div,sum_sub_distrib,← sum_filter] at hh
  change (∑ i : S, u i.val * mass (E i.val)) + mass (1 - ∑ i : S, E i.val)/32 ≤ _
  rw [sum_coe_sort S (fun i => u i*mass (E i)),sum_coe_sort S E]
  unfold mass at hh hc ⊢
  rw [← ht,normalizedTrace_sub,Complex.sub_re,normalizedTrace_sum,Complex.re_sum,
    normalizedTrace_sum,Complex.re_sum]
  exact hh.trans hc

variable {h : ℕ} [NeZero h] {W : Fin h → UnitaryMatrix m} {w : Window} {g : ℝ}

end
end MIPStar.Connes.ShortBand
