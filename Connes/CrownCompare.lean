module

public import Connes.CrownEnergy

@[expose] public section
/-! FINITE2 §2. Compare the two auxiliary Markov energies with the energy
of the original tuple. We use a crude factor six for the expanded tuple. -/

namespace MIPStar.Connes.Crown.Base

open ConnesSeven ThomGame.Analysis Grid Finset
noncomputable section
variable {d : ℕ} (B : Base d) (X : CMatrix d)

private theorem squares19 : ∑ n : F, (n.val : ℝ)^2 = 2109 := by
  norm_cast

private theorem sum19 (x : UnitaryMatrix d) :
    ∑ n : F, disp (x^n.val) X ^ 2 ≤ 2109 * disp x X ^ 2 := by
  calc
    _ ≤ ∑ n : F, ((n.val : ℝ)*disp x X) ^ 2 :=
      sum_le_sum fun i _ => pow_le_pow_left₀ (disp_pos _ _) (disp_pow _ _ _) 2
    _ = _ := by simp only [mul_pow, ← sum_mul, squares19]

/-- Recover every original generator displacement using the exponent one. -/
theorem powers_single (i : Fin 5) :
    disp (B.H i) X ^ 2 ≤ 380 * cost B.powers X := by
  have e := cost_single B.powers X (index (i,1))
  simp only [powers, Equiv.symm_apply_apply, show (1 : F).val = 1 by decide, pow_one] at e
  norm_num at e
  exact e

theorem powers_le : cost B.powers X ≤ 6 * ∑ i, disp (B.H i) X ^ 2 := by
  have u := sum_le_sum (s := univ) (fun i _ => sum19 X (B.H i))
  rw [← mul_sum, ← sum_pow B (fun y => disp y X ^ 2), cost_sum] at u
  norm_num at u
  linarith only [u,cost_pos B.powers X]

private theorem sum5 {E : Type*} [AddCommMonoid E] (f : Fin 5 → E) :
    ∑ i, f i = f 0+(f 1+(f 2+(f 3+f 4))) := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  rfl

private theorem sum6 {E : Type*} [AddCommMonoid E] (f : Fin 6 → E) :
    ∑ i, f i = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  rfl

private theorem sum9 {E : Type*} [AddCommMonoid E] (f : Fin 9 → E) :
    ∑ i, f i = f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+f 8))))))) := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  rfl

/-- The five-cyclic and shear subtuples account for all but the rotation. -/
theorem split_cost :
    36 * cost B.G X = 20 * cost B.H X + disp B.r X ^ 2 +
      (disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) := by
  have m := cost_sum B.G X
  have n := cost_sum B.H X
  rw [sum9] at m
  rw [sum5] at n
  norm_num at m n
  rw [← m, ← n]
  change disp B.a X ^ 2 + (disp B.b X ^ 2 + (disp B.c X ^ 2 + (disp B.d1 X ^ 2 +
    (disp B.e X ^ 2 + (disp B.r X ^ 2 + (disp B.t X ^ 2 +
    (disp B.u X ^ 2 + disp B.v X ^ 2))))))) =
    disp B.a X ^ 2 + (disp B.b X ^ 2 + (disp B.c X ^ 2 + (disp B.d1 X ^ 2 +
      disp B.e X ^ 2))) + disp B.r X ^ 2 + _
  ring

private theorem comm_sq (x y : UnitaryMatrix d) :
    disp (ck x y) X ^ 2 ≤ 8 * (disp x X ^ 2 + disp y X ^ 2) := by
  apply (pow_le_pow_left₀ (disp_pos _ _) (disp_ck x y X) 2).trans
  linarith only [sq_nonneg (disp x X - disp y X)]

theorem shears_le : cost B.shears X ≤ disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2 := by
  have l := cost_sum B.shears X
  rw [sum6] at l
  norm_num at l
  change disp B.t X ^ 2 + (disp (ck B.t B.u) X ^ 2 + (disp (ck B.u B.v) X ^ 2 +
    (disp B.u X ^ 2 + (disp B.v X ^ 2 + disp (ck B.v B.t) X ^ 2)))) =
      24 * cost B.shears X at l
  linarith only [l,comm_sq X B.t B.u,comm_sq X B.u B.v,comm_sq X B.v B.t,
    cost_pos B.shears X]

/-- Single inequality for the three terms in the smoothing distance estimate. -/
theorem weighted_distance :
    46 * Real.sqrt (cost B.powers X) + 46 * Real.sqrt (cost B.shears X) + disp B.r X ≤
    1024 * Real.sqrt (cost B.G X) := by
  have g := B.split_cost X
  have p := B.powers_le X
  rw [cost_sum] at p
  norm_num at p
  have u := B.shears_le X
  have h := cost_pos B.H X
  have a := cost_pos B.powers X
  have b := cost_pos B.shears X
  have c := Real.sq_sqrt (cost_pos B.G X)
  have t := sq_nonneg (disp B.r X)
  have hr : disp B.r X ≤ 6 * Real.sqrt (cost B.G X) := by
    apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
    linarith only [c,g,u,h,b]
  have hp : Real.sqrt (cost B.powers X) ≤ 15 * Real.sqrt (cost B.G X) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by linarith only [g,c,p,h,u,b,t]⟩
  have ht : Real.sqrt (cost B.shears X) ≤ 6 * Real.sqrt (cost B.G X) := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by linarith only [g,c,h,u,t]⟩
  linarith only [hp,ht,hr,Real.sqrt_nonneg (cost B.G X)]

#print axioms powers_single
#print axioms weighted_distance

end
end MIPStar.Connes.Crown.Base
