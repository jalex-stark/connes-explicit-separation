module

public import Connes.Accel.Combine
public import Connes.CrownReach

@[expose] public section
/-! Telescoping along arbitrary trajectories, and a unital completely
positive implementation for ordinary matrix inputs. -/
namespace MIPStar.Connes.Accel

open ThomGame.Analysis Crown
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d n r : ℕ} {G : Fin 9 → UnitaryMatrix d} {q : ℝ}

def Follows (G : Fin 9 → UnitaryMatrix d) (q : ℝ) (Z : ℕ → CMatrix d) (n : ℕ) :=
  ∀ i < n, Motion G q (Z i) (Z (i+1))

theorem Follows.bound {Z : ℕ → CMatrix d} (h : Follows G q Z n) (hq : 0 ≤ q) :
    hsNorm (Z 0 - Z n) + 1024 * Real.sqrt (cost G (Z n)) ≤
      1024 * Real.sqrt (cost G (Z 0)) + n*((2^44+2^22)*q) ∧
    Real.sqrt (cost G (Z n)) ≤ tiny (2*n)*Real.sqrt (cost G (Z 0)) + 2^35*q := by
  induction n with
  | zero =>
    rw [sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero,Nat.mul_zero,tiny,
      pow_zero,one_mul]
    exact ⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have t := h n (Nat.lt_succ_self n)
    constructor
    · rw [Nat.cast_succ]
      linarith only [a,triangle (Z 0) (Z n) (Z (n+1)),t.distance,t.gain,
        Real.sqrt_nonneg (cost G (Z n))]
    · rw [Nat.mul_succ,tiny_plus,show tiny 2 = 1/4 by norm_num [tiny]]
      linarith only [b,t.gain,hq]

structure Active (G : Fin 9 → UnitaryMatrix d) (Φ : CMatrix d →CP CMatrix d) (q : ℝ) : Prop where
  one : Φ 1 = 1
  trace : ∀ X, normalizedTrace (Φ X) = normalizedTrace X
  op : ∀ X, matrixOpNorm X ≤ 1 → matrixOpNorm (Φ X) ≤ 1
  step : ∀ X, matrixOpNorm X ≤ 1 → Motion G q X (Φ X)

namespace Active

variable {Φ : CMatrix d →CP CMatrix d} (h : Active G Φ q)
include h

theorem unit (n : ℕ) : chain Φ n 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [chain_succ,h.one,ih]

theorem preserves (n : ℕ) (X : CMatrix d) : normalizedTrace (chain Φ n X) = normalizedTrace X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [chain_succ,ih,h.trace]

theorem contracts (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    matrixOpNorm (chain Φ n X) ≤ 1 := by
  induction n generalizing X with
  | zero => exact hx
  | succ n ih => rw [chain_succ]; exact ih _ (h.op X hx)

theorem follows (n : ℕ) (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    Follows G q (fun i => chain Φ i X) n := by
  intro i _
  change Motion G q (chain Φ i X) (chain Φ (i+1) X)
  rw [chain_last]
  exact h.step _ (h.contracts _ _ hx)

theorem ready [NeZero d] (hr : r ≤ 3800) (hq : 0 ≤ q) (hqr : q ≤ tiny (r+55)) :
    Ready G (tiny r) := by
  refine ⟨chain Φ 1920,h.unit _,h.preserves _,(tiny_pos _).le,?_,?_⟩
  · intro X hx
    rw [inverse_root,← cost_egy]
    have t := ((h.follows 1920 X hx).bound hq).1
    have a : ((1920:ℕ):ℝ)*((2^44+2^22)*q) ≤ tiny r := by
      apply le_trans _ (tiny_mul (m:=55) (n:=r+55) le_rfl)
      apply le_trans _ (mul_le_mul_of_nonneg_left hqr (by positivity))
      rw [Nat.cast_ofNat]
      linarith only [hq]
    exact ((le_add_of_nonneg_right (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans t).trans
      (add_le_add le_rfl a)
  · intro X hx
    rw [← cost_egy]
    have t := ((h.follows 1920 X hx).bound hq).2
    have z : Real.sqrt (cost G X) ≤ 1 := by
      rw [cost_egy]
      exact (matrixCoordinateEnergy_sqrt_le_hsNorm G X).trans
        ((hsNorm_le_matrixOpNorm X).trans hx)
    have a : tiny (2*1920) * Real.sqrt (cost G X) ≤ tiny (r+1) :=
      (mul_le_of_le_one_right (tiny_pos _).le z).trans (tiny_anti (by omega))
    have b : 2^35 * q ≤ tiny (r+1) :=
      (mul_le_mul_of_nonneg_left hqr (by positivity)).trans (tiny_mul (by omega))
    exact t.trans ((add_le_add a b).trans_eq (tiny_two r))

end Active
#print axioms Active.ready
end
end MIPStar.Connes.Accel
