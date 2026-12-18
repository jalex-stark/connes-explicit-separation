module

public import Connes.SixGap.Final
public import Connes.CrownSpare

@[expose] public section
/-!
# Distance estimates with independent entries

The comparisons are as in CrownCompare. Its power estimate on the
all-equal five-tuple gives the scalar estimate needed on each line here.
The shear estimate uses only the two entries r,t. Crown.spare_aux combines
the estimates with room for the tail of the smoothing series.
-/

namespace MIPStar.Connes.SixGap

open Crown Crown.Grid ThomGame.Analysis Weighted ConnesSeven Finset

variable {d : ℕ} (B : Six d) (X : CMatrix d)

/-- Use the first power to recover every original displacement. -/
theorem powers_single (i : Fin 5) :
    disp (B.H i) X ^ 2 ≤ 380 * cost B.powers X := by
  have e := cost_single B.powers X (Base.index (i,1))
  simp only [Six.powers, Equiv.symm_apply_apply, show (1 : F).val = 1 by decide, pow_one] at e
  norm_num at e
  exact e

private theorem line_bound (x : UnitaryMatrix d) :
    ∑ n : F, disp (x ^ n.val) X ^ 2 ≤ 2280 * disp x X ^ 2 := by
  let C : Base d := ⟨x,1,1,1⟩
  have a (i : Fin 5) : C.H i = x := by
    fin_cases i <;> simp [Base.H, Base.d1, Base.e, Base.b, Base.c, C, ad]
  have u := C.powers_le X
  have w := cost_sum C.powers X
  rw [C.sum_pow (fun y => disp y X ^ 2)] at w
  simp only [a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at u w
  linarith only [u,w]

theorem powers_le : cost B.powers X ≤ 6 * ∑ i, disp (B.H i) X ^ 2 := by
  have u := sum_le_sum (s := univ) (fun i _ => line_bound X (B.H i))
  rw [← mul_sum, ← sum_pow B (fun y => disp y X ^ 2), cost_sum] at u
  norm_num at u
  linarith only [u]

theorem shears_le : cost B.shears X ≤ disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2 :=
  (⟨1, B.r, B.t, 1⟩ : Base d).shears_le X

/-- The 5 + 1 + 3 decomposition of the nine displacements. -/
theorem split_cost :
    36 * cost B.G X = 20 * cost B.H X + disp B.r X ^ 2 +
      (disp B.t X ^ 2 + disp B.u X ^ 2 + disp B.v X ^ 2) := by
  have m := cost_sum B.G X
  have n := cost_sum B.H X
  norm_num at m n
  rw [← m, ← n]
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  change disp B.a X ^ 2 + (disp B.b X ^ 2 + (disp B.c X ^ 2 + (disp B.d1 X ^ 2 +
    (disp B.e X ^ 2 + (disp B.r X ^ 2 + (disp B.t X ^ 2 +
    (disp B.u X ^ 2 + disp B.v X ^ 2))))))) =
    disp B.a X ^ 2 + (disp B.b X ^ 2 + (disp B.c X ^ 2 + (disp B.d1 X ^ 2 +
      disp B.e X ^ 2))) + disp B.r X ^ 2 + _
  ring

/-- The initial distance in a block, leaving room for the later tail. -/
theorem weighted_distance :
    46 * Real.sqrt (cost B.powers X) + 46 * Real.sqrt (cost B.shears X) + disp B.r X ≤
      976 * Real.sqrt (cost B.G X) := by
  have p := powers_le B X
  rw [cost_sum] at p
  norm_num at p
  exact spare_aux (cost_pos _ _) (cost_pos _ _) (cost_pos _ _) (cost_pos _ _)
    (split_cost B X) p (shears_le B X)

end MIPStar.Connes.SixGap
