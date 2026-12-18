module

public import Connes.ThermalDistance

@[expose] public section
/-! THERMAL §3. A smoothness coefficient of 256 at every contraction,
using nine iterations of a bistochastic map. -/
namespace MIPStar.Connes.Thermal

open ThomGame.Analysis Crown
open Weighted (budget budget_zero)
open Cascade (Active Motion)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n r : ℕ} {G : Fin 9 → UnitaryMatrix d} {q β : ℝ}
    {Φ : CMatrix d →CP CMatrix d}

def Ready (U : Fin h → UnitaryMatrix d) (β : ℝ) : Prop :=
  ∃ F : CMatrix d →CP CMatrix d, F 1 = 1 ∧
    (∀ X, normalizedTrace (F X) = normalizedTrace X) ∧
    FiniteUCPDefectControl U F.toLinearMap ((1/2)^16) β

theorem coefficient : (Real.sqrt ((1/2 : ℝ)^16))⁻¹ = 256 := by
  rw [show (1/2 : ℝ)^16 = (1/256)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  norm_num

theorem Ready.weaken {U : Fin h → UnitaryMatrix d} (g : Ready U β) : Crown.Ready U β := by
  obtain ⟨F,h1,ht,hc⟩ := g
  refine ⟨F,h1,ht,hc.beta_nonneg,?_,hc.energy⟩
  intro X hx
  have t := hc.distance X hx
  rw [coefficient] at t
  rw [inverse_root]
  exact t.trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) le_rfl)

def Local (G : Fin 9 → UnitaryMatrix d) (Φ : CMatrix d →CP CMatrix d) (q : ℝ) : Prop :=
  ∀ X, matrixOpNorm X ≤ 1 →
    hsNorm (X - Φ X) ≤ 246*Real.sqrt (cost G X) + 2^16*q

theorem shrink {X Y : CMatrix d} (z : Motion G q X Y) (hq : 0 ≤ q) :
    Real.sqrt (cost G Y) ≤ Real.sqrt (cost G X)/28 + (7*2^30+2^22)*q := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [z.gain,sq_nonneg (Real.sqrt (cost G X)/28-7*2^30*q),sq_nonneg q,
    mul_nonneg (Real.sqrt_nonneg (cost G X)) hq]

theorem travel (a : Active G Φ q) (b : Local G Φ q) (hq : 0 ≤ q)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) (n : ℕ) :
    hsNorm (X - chain Φ n X) + 256 * Real.sqrt (cost G (chain Φ n X)) ≤
      256 * Real.sqrt (cost G X) + n*((7*2^38+2^30+2^16)*q) := by
  induction n with
  | zero =>
    change hsNorm (X-X) + 256 * Real.sqrt (cost G X) ≤ _
    rw [sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ n ih =>
    have t := a.contracts n _ hx
    rw [Nat.cast_succ,chain_last]
    linarith only [ih,triangle X (chain Φ n X) (Φ (chain Φ n X)),b _ t,
      shrink (a.step _ t) hq,Real.sqrt_nonneg (cost G (chain Φ n X))]

theorem ready [NeZero d] (hr : r ≤ 499)
    (a : Active G Φ (tiny (r+44))) (b : Local G Φ (tiny (r+44))) :
    Ready G (tiny r) := by
  refine ⟨chain Φ 9,a.unit _,a.preserves _,(tiny_pos _).le,?_,?_⟩
  · intro X hx
    rw [coefficient,← cost_egy]
    have t := travel a b (tiny_pos _).le X hx 9
    have v : ((9:ℕ):ℝ)*((7*2^38+2^30+2^16)*tiny (r+44)) ≤ tiny r := by
      apply le_trans _ (tiny_mul (m:=44) (n:=r+44) le_rfl)
      rw [Nat.cast_ofNat]
      linarith only [tiny_pos (r+44)]
    exact ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans t).trans
      (add_le_add le_rfl v)
  · intro X hx
    rw [← cost_egy]
    have z : Real.sqrt (cost G X) ≤ budget 0 1 := by
      rw [cost_egy,budget_zero]
      exact (matrixCoordinateEnergy_sqrt_le_hsNorm G X).trans
        ((hsNorm_le_matrixOpNorm X).trans hx)
    have t := a.follows 9 X hx
    rw [show tiny (r+44) = budget (r+12+32) 1 by rw [budget,mul_one]] at t
    have u := t.fast (by norm_num) z (Nat.zero_le _) (by norm_num; omega)
    rw [budget,mul_one] at u
    exact u.trans (tiny_anti (by omega))

#print axioms Ready.weaken
#print axioms ready
end
end MIPStar.Connes.Thermal
