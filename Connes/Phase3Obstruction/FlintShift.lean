import Connes.Phase3Obstruction.FlintGap

/-! Rebalance the two ScaleBound parameters. At length 5600 a
relative shear gap of 1/106 leaves room for the earlier cutoff. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open AltPort Crown Heat Thermal
set_option maxHeartbeats 790000
set_option maxRecDepth 12120
variable {d h n s : ℕ} [NeZero d] [NeZero h] {U : Fin h → UnitaryMatrix d} {q : ℝ}
def Shift (U : Fin h → UnitaryMatrix d) (q : ℝ) :=
  ∀ X, matrixOpNorm X ≤ 1 → 1/106 * cost U X ≤ hsNorm (X-matrixLazyMarkov U X)^2 + q^2

local notation "M" => matrixLazyMarkov U

omit [NeZero d] [NeZero h] in
theorem Shift.raise {u : ℝ} (g : Shift U q) (hp : 0 ≤ q) (hu : q ≤ u) : Shift U u := by
  intro X hx
  exact (g _ hx).trans (add_le_add le_rfl (pow_le_pow_left₀ hp hu 2))

theorem sum_drop (g : Shift U q) (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    hsNorm X^2 - hsNorm (heat U n X)^2 ≤
      106*(cost U X + hsNorm (X-M X)^2) + 212*n*q^2 := by
  induction n generalizing X with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,sub_self]
    have t := cost_pos U X
    positivity
  | succ n ih =>
    have t := ih (M X) ((matrixLazyMarkov_matrixOpNorm_le U _).trans hx)
    have p := g X hx
    rw [heat,pow_succ (matrixLazyMarkov U),Module.End.mul_apply,Nat.cast_succ]
    unfold heat at t
    linarith only [strong_drop U X,t,drop U X,p]

theorem cap (g : Shift U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    hsNorm X^2 - hsNorm (heat U j X)^2 ≤ 108*cost U X + 212*j*q^2 := by
  cases j with
  | zero =>
    rw [heat,pow_zero,Module.End.one_apply,sub_self]
    have t := cost_pos U X
    positivity
  | succ j =>
    have a := sum_drop g j (M X) ((matrixLazyMarkov_matrixOpNorm_le U X).trans hx)
    have eq : heat U (j+1) X = heat U j (M X) := by
      rw [heat,pow_succ,Module.End.mul_apply]
    rw [eq,Nat.cast_succ]
    linarith only [a,drop U X,strong_drop U X,sq_nonneg (hsNorm (X-M X)),sq_nonneg q]

theorem rate (g : Shift U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    cost U (M X) - 106*q^2 ≤ (105/107)*(cost U X - 106*q^2) := by
  have a := g _ hx
  have b := g _ ((matrixLazyMarkov_matrixOpNorm_le U X).trans hx)
  linarith only [a,b,strong_drop U X]

theorem cumulative (g : Shift U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (j : ℕ) :
    cost U (heat U j X) - 106*q^2 ≤ (105/107)^j * (cost U X - 106*q^2) := by
  induction j with
  | zero => rw [heat,pow_zero,Module.End.one_apply,pow_zero,one_mul]
  | succ j ih =>
    have t := rate g _ (heat_op U j hx)
    rw [show heat U (j+1) X = M (heat U j X) by rw [heat,pow_succ',Module.End.mul_apply],
      pow_succ' (105/107:ℝ),mul_assoc]
    exact t.trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem capAt (g : Shift U q) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1)
    (m : ℕ) (hn : n = m+m) :
    length U n X^2 ≤ 108*cost U X + 212*m*q^2 := by
  rw [hn,twice]
  exact cap g X hx m

theorem shortSquared (hn : n = 5600) (g : Shift U q) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    length U n X ^ 2 ≤ 108 * cost U X + 593600*q^2 := by
  have a := capAt (m:=2800) g X hx (hn.trans (by decide))
  rw [Nat.cast_ofNat] at a
  linarith only [a]

omit [NeZero d] [NeZero h] in
theorem decay (hn : 5600 = n) : (105/107:ℝ)^n ≤ tiny 150 := by
  apply (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show 37*150 ≤ n by omega)).trans
  rw [pow_mul,tiny]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

theorem heatSquared
    (hn : 5600 = n) (g : Shift U (4/5*tiny s)) (hr : s ≤ 75)
    {X : CMatrix d} (hx : matrixOpNorm X ≤ 1) :
    cost U (heat U n X) ≤ 69*tiny s^2 := by
  have m : cost U X ≤ 1 := by
    rw [cost_egy]
    exact (matrixCoordinateEnergy_le_hsNorm_sq U X).trans
      ((pow_le_pow_left₀ (hsNorm_nonneg _) ((hsNorm_le_matrixOpNorm X).trans hx) 2).trans_eq
        (one_pow _))
  have e : (105/107:ℝ)^n ≤ (tiny s)^2 := by
    rw [tiny_pow]
    exact (decay hn).trans (tiny_anti (by omega))
  have a := mul_le_of_le_one_right (show (0:ℝ) ≤ (105/107)^n by positivity)
    (show cost U X - 106*(4/5*tiny s)^2 ≤ 1 by linarith only [m,sq_nonneg (tiny s)])
  linarith only [cumulative g X hx n,a,e,sq_nonneg (tiny s)]

#print axioms shortSquared
#print axioms heatSquared
end MIPStar.Connes.Phase3Obstruction.Flint
