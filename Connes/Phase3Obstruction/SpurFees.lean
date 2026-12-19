import Connes.Phase3Obstruction.SpurLocal

/-! Specialize HingePath to the 1/100 relative shear gap. -/
namespace MIPStar.Connes.Phase3Obstruction.Spur
open AltPort Crown Heat Thermal Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
variable {d h n j : ℕ} {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {f : ℕ → ℝ}
local notation "M" => matrixLazyMarkov U

def Fees (U : Fin h → UnitaryMatrix d) (X : CMatrix d) (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i < n, 0 ≤ f i ∧ Gap U (f i) (heat U i X)

variable [NeZero d] [NeZero h]

theorem spent (g : Fees U X (j+1) f) :
    let Y := heat U (j+1) X
    hsNorm X^2 - hsNorm Y^2 + 100*(cost U Y + hsNorm (Y - M Y)^2) ≤
      102*cost U X + 200*∑ i ∈ range (j+1), (f i)^2 := by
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
end MIPStar.Connes.Phase3Obstruction.Spur
