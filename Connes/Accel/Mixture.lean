module

public import Connes.Weighted.Channels

@[expose] public section
/-! Convex combinations of conjugations via the upper bounds of their
real linear functionals. The formulation avoids expanding powers of a
Markov operator into sums over words. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown Weighted
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {d h n : ℕ} {F G : Chan d}

def Mixed (F : Chan d) : Prop :=
  ∀ (p : Chan d →ₗ[ℝ] ℝ) (b : ℝ), (∀ u : UnitaryMatrix d, p (act u) ≤ b) → p F ≤ b

def pre (F : Chan d) : Chan d →ₗ[ℝ] Chan d where
  toFun G := F*G
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def post (G : Chan d) : Chan d →ₗ[ℝ] Chan d where
  toFun F := F*G
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

theorem action_one : act (1 : UnitaryMatrix d) = (1:Chan d) := by
  apply LinearMap.ext
  intro X
  change (1:CMatrix d) * X * star (1:CMatrix d) = X
  simp

theorem action_mul (u v : UnitaryMatrix d) : act (u*v) = act u * act v :=
  LinearMap.ext fun X => act_mul u v X

theorem mixed_unit : Mixed (1:Chan d) := by
  intro p b h
  exact (congrArg p action_one).symm.le.trans (h 1)

theorem Mixed.mul (u : Mixed F) (v : Mixed G) : Mixed (F*G) := by
  intro p b h
  apply u (p.comp (post G)) b
  intro x
  apply v (p.comp (pre (act x))) b
  intro y
  change p (act x * act y) ≤ b
  rw [← action_mul]
  exact h _

theorem Mixed.pow (u : Mixed F) (k : ℕ) : Mixed (F^k) := by
  induction k with
  | zero => rw [pow_zero]; exact mixed_unit
  | succ k ih => rw [pow_succ]; exact ih.mul u

theorem chan_scale (r : ℝ) (F : Chan d) : (r:ℂ) • F = r • F := by
  apply LinearMap.ext
  intro X
  rw [LinearMap.smul_apply, LinearMap.smul_apply,Complex.coe_smul]

theorem mixed_lazy [NeZero h] (U : Fin h → UnitaryMatrix d) :
    Mixed (matrixLazyMarkov U) := by
  intro p b hU
  have a : p (LinearMap.id : Chan d) ≤ b := mixed_unit p b hU
  have t : ∑ i, (p (act (U i)) + p (act (U i)⁻¹)) ≤ (h:ℝ)*(2*b) := by
    calc
      _ ≤ ∑ _ : Fin h, 2*b :=
        Finset.sum_le_sum fun _ _ => (add_le_add (hU _) (hU _)).trans_eq (two_mul _).symm
      _ = _ := by simp
  simp only [matrixLazyMarkov,chan_scale,map_add,map_smul,map_sum,smul_eq_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 1/2))
    (mul_le_mul_of_nonneg_left t (lazyMarkovWeight_nonneg _))).trans_eq
  rw [← mul_assoc (lazyMarkovWeight h),lazyMarkovWeight_mul_card]
  ring

theorem mixed_rotate (r : UnitaryMatrix d) : Mixed (rotateMap r) := by
  intro p b h
  have a : p (LinearMap.id : Chan d) ≤ b := mixed_unit p b h
  simp only [rotateMap,chan_scale,map_add,map_smul,smul_eq_mul]
  linarith only [a,h r,h r⁻¹]

theorem mixed_mid (B : Base d) (n : ℕ) : Mixed (mid B n) :=
  (mixed_rotate _).mul ((mixed_lazy _).pow _)

theorem mixed_block (B : Base d) (n : ℕ) : Mixed (Weighted.block B n) :=
  ((mixed_lazy _).pow _).mul (mixed_mid B n)

theorem mixed_track (B : Base d) (w : Track n) : Mixed (track B w) := by
  rcases w with ⟨i,j⟩
  fin_cases i
  · exact (mixed_lazy B.shears).pow j.val
  · exact (mixed_lazy B.powers).pow j.val
  · exact ((mixed_lazy B.powers).pow j.val).mul (mixed_mid B n)

#print axioms mixed_block
#print axioms mixed_track
end
end MIPStar.Connes.Accel
