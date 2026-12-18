module

public import Connes.HeatPath
public import Connes.Accel.Ledger
public import Connes.Accel.SumPath

@[expose] public section
/-! HINGE §1. Inhomogeneous heat paths. Control the positive form
from the sum of local squared errors, without a path-length factor. -/
namespace MIPStar.Connes.Hinge
open ThomGame.Analysis Crown Heat Thermal Finset
open Accel (Fees)
variable {d h n j : ℕ} [NeZero d] [NeZero h]
  {U : Fin h → UnitaryMatrix d} {X : CMatrix d} {f : ℕ → ℝ}
local notation "M" => matrixLazyMarkov U

theorem spent (g : Fees U X (j+1) f) :
    let Y := heat U (j+1) X
    hsNorm X^2 - hsNorm Y^2 + 200*(cost U Y + hsNorm (Y - M Y)^2) ≤
      202*cost U X + 400*∑ i ∈ range (j+1), (f i)^2 := by
  induction j with
  | zero =>
    dsimp only
    rw [heat,pow_one,sum_range_one]
    linarith only [drop U X,strong_drop U X,sq_nonneg (hsNorm (X-M X)),sq_nonneg (f 0)]
  | succ j ih =>
    let Z := heat U (j+1) X
    have a := ih fun i hi => g i (by omega)
    have b := (g (j+1) (by omega)).2
    unfold Accel.Gap at b
    have eq : heat U (j+1+1) X = M Z := by rw [heat,pow_succ',Module.End.mul_apply]
    dsimp only at a ⊢
    rw [eq,sum_range_succ]
    dsimp only [Z] at *
    linarith only [a,b,drop U (heat U (j+1) X),strong_drop U (heat U (j+1) X)]

theorem short (hn : n = 2^18) (g : Fees U X n f) {q : ℝ} (hq : 0 ≤ q)
    (hb : ∑ i ∈ range n, (f i)^2 ≤ 2^18*q^2) :
    length U n X ≤ 15*Real.sqrt (cost U X) + 10240*q := by
  let j := n/2 - 1
  have w : n = (j+1)+(j+1) := by unfold j; omega
  have e : j+1 ≤ n := by omega
  have u := spent (j:=j) (f:=f) (U:=U) (X:=X) fun i hi => g i (by omega)
  have t := (sum_le_sum_of_subset_of_nonneg (range_mono e)
    (fun i _ _ => sq_nonneg (f i))).trans hb
  apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
  rw [w,twice]
  dsimp only at u
  linarith only [u,t,Real.sq_sqrt (cost_pos U X),cost_pos U (heat U (j+1) X),
    sq_nonneg (hsNorm (heat U (j+1) X-M (heat U (j+1) X))),
    cost_pos U X,mul_nonneg (Real.sqrt_nonneg (cost U X)) hq]

#print axioms spent
#print axioms short
end MIPStar.Connes.Hinge
