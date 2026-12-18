module

public import Connes.CrownTuned

@[expose] public section
/-! FINITE2 §2. Realize the two smoothers at the larger numerical threshold. -/
namespace MIPStar.Connes.Crown

open ThomGame.Analysis RootSOS
noncomputable section

theorem fixed_heat {d h : ℕ} [NeZero d] [NeZero h] {lam ε : ℝ}
    (U : Fin h → UnitaryMatrix d) (hl : 1/512 ≤ lam) (hm : lam ≤ 1)
    (hp : 0 ≤ ε) (he : ε ≤ tiny 18960) (hg : FiniteMatrixWeakGap U lam ε) :
    Good U (2^26) (heatError (tiny 4550)) := by
  intro X hx
  rw [cost_egy, cost_egy]
  obtain ⟨a,b⟩ := tuned_budget hl hp he
  exact heat_tuned U hl hm hp hg _ a b X hx

/-- The explicit defect scale for both arrays. Neither matrix size nor a
compactness modulus occurs in this result. -/
theorem Base.Inputs.fixed {d : ℕ} [NeZero d] {B : Base d}
    (g : B.Inputs (tiny 19000)) :
    Ready B.H (tiny 4550) ∧ Ready B.G (tiny 4550) := by
  have p := tiny_pos 19000
  have s : 81920*(512*tiny 19000) ≤ 1 := by
    have m := tiny_anti (show 30 ≤ 19000 by decide)
    rw [show tiny 30 = ((2 : ℝ)^30)⁻¹ by norm_num [tiny]] at m
    linarith
  have u := fixed_heat B.powers (by norm_num) (by norm_num) (by positivity)
    (tiny_mul (by decide)) (g.weak s)
  have a : 4*(512*tiny 19000) ≤ tiny 18960 := by
    rw [← mul_assoc, show (4:ℝ)*512=2^11 by norm_num]
    exact tiny_mul (by decide)
  have v := fixed_heat B.shears (by norm_num) (by norm_num) (by positivity) a
    (shear_weak_gap _ (by positivity) g.shear_rows)
  refine g.ready_pair u v ?_ ?_ (tiny_pos _).le ?_
  · rw [error_val]; exact tiny_anti (by decide)
  · rw [error_val]
    apply le_trans _ (tiny_mul (m := 5) (n := (4550+20)*2) (k := 4550) (by decide))
    exact mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le
  · rw [error_val, tiny_pow]
    exact tiny_mul (by decide)

#print axioms Base.Inputs.fixed

end
end MIPStar.Connes.Crown
