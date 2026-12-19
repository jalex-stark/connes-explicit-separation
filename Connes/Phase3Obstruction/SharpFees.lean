import Connes.Phase3Obstruction.SharpGap

/-! Specialize Accel.SumPath and HingePath to the lamp charges
and the stronger 1/58 relative gap. -/
namespace MIPStar.Connes.Phase3Obstruction.Sharp
open AltPort Crown Heat Thermal Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {f : ℕ → ℝ}
local notation "M" => matrixLazyMarkov U

def Gap (U : Fin h → UnitaryMatrix d) (q : ℝ) (X : CMatrix d) :=
  cost U X / 58 ≤ hsNorm (X - matrixLazyMarkov U X)^2 + q^2

def Fees (U : Fin h → UnitaryMatrix d) (X : CMatrix d) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i < n, 0 ≤ f i ∧ Gap U (f i) (heat U i X)

variable [NeZero d] [NeZero h]

theorem Fees.sums (h : Fees U X n f) (m : ℕ) :
    (58 + ((n-m:ℕ):ℝ))*cost U (heat U n X) ≤
      58*((1-1/58:ℝ)^(min n m)*cost U X + ∑ i ∈ range n, (f i)^2) := by
  induction n with
  | zero =>
    simp only [heat,pow_zero,Module.End.one_apply,one_mul,zero_tsub,Nat.cast_zero,
      Nat.zero_min,sum_range_zero,add_zero,le_refl]
  | succ n ih =>
    let Y := heat U n X
    let T := matrixLazyMarkov U Y
    have a := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have gap : cost U Y / 58 ≤ hsNorm (Y-T)^2 + (f n)^2 := (h n (Nat.lt_succ_self n)).2
    have drop : cost U T ≤ cost U Y - hsNorm (Y-T)^2 := by
      rw [cost_egy,cost_egy]
      exact finiteUCP_matrix_energy_drop U Y
    have eq : heat U (n+1) X = T := by rw [heat,pow_succ',Module.End.mul_apply]
    rw [eq,sum_range_succ]
    change (58+((n-m:ℕ):ℝ))*cost U Y ≤ _ at a
    rcases lt_or_ge n m with hlt | hge
    · rw [min_eq_left hlt.le,Nat.sub_eq_zero_of_le hlt.le,Nat.cast_zero] at a
      rw [min_eq_left hlt,Nat.sub_eq_zero_of_le hlt,Nat.cast_zero,pow_succ]
      have hn : 0 ≤ ∑ i ∈ range n, (f i)^2 := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [a,drop,gap,hn]
    · have u := drop.trans (sub_le_self _ (sq_nonneg _))
      rw [min_eq_right hge] at a
      rw [min_eq_right (by omega : m ≤ n+1),Nat.succ_sub hge,Nat.cast_succ]
      linarith only [a,drop,gap,u,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (n-m))]

theorem spent (g : Fees U X (j+1) f) :
    let Y := heat U (j+1) X
    hsNorm X^2 - hsNorm Y^2 + 58*(cost U Y + hsNorm (Y - M Y)^2) ≤
      60*cost U X + 116*∑ i ∈ range (j+1), (f i)^2 := by
  induction j with
  | zero =>
    dsimp only
    rw [heat,pow_one,sum_range_one]
    linarith only [drop U X,strong_drop U X,sq_nonneg (hsNorm (X-M X)),sq_nonneg (f 0)]
  | succ j ih =>
    let Z := heat U (j+1) X
    have a := ih fun i hi => g i (by omega)
    have b := (g (j+1) (by omega)).2
    unfold Gap at b
    have eq : heat U (j+1+1) X = M Z := by rw [heat,pow_succ',Module.End.mul_apply]
    dsimp only at a ⊢
    rw [eq,sum_range_succ]
    dsimp only [Z] at *
    linarith only [a,b,drop U (heat U (j+1) X),strong_drop U (heat U (j+1) X)]

#print axioms spent
#print axioms Fees.sums
end MIPStar.Connes.Phase3Obstruction.Sharp
