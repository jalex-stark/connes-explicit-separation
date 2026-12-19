import Connes.Phase3Obstruction.TangentLift
import Connes.Phase3Obstruction.TangentAxis

/-! Average the displacement along the central line before applying
the bound on the commutator. The largest mean distance on the
nineteen-point interval is nine, attained at the endpoints. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

def gap (k z : F) : ℕ := (k.val-z.val)+(z.val-k.val)

theorem gap_avg (k : F) : avg (fun z => (gap k z : ℝ)) ≤ 9 := by
  have h : ∀ i : F, (∑ z : F, gap i z) ≤ 171 := by decide
  have v : ∑ z : F, (gap k z : ℝ) ≤ 171 := by exact_mod_cast h k
  change (1/19:ℝ)*(∑ z : F, (gap k z : ℝ)) ≤ _
  linarith only [v]

theorem digits (x : UnitaryMatrix d) (X : CMatrix d) (k z : F) :
    hsNorm (act (x^k.val) X - act (x^z.val) X) ≤ gap k z * disp x X := by
  have m (k z : F) (h : z.val ≤ k.val) :
      hsNorm (act (x^k.val) X - act (x^z.val) X) ≤ gap k z * disp x X := by
    rw [gap,Nat.sub_eq_zero_of_le h,add_zero]
    conv_lhs => rw [show k.val = z.val + (k.val-z.val) by omega,pow_add,act_mul,←map_sub,act_norm]
    exact disp_pow x _ X
  rcases le_total z.val k.val with h|h
  · exact m k z h
  rw [hsNorm_sub_comm,show gap k z = gap z k from Nat.add_comm _ _]
  exact m z k h

theorem cross (x y : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    (dot3 (metric d)).dot (Skew.off x y X) (Skew.off x y X) ≤
      162 * price (ck x y) 1 X := by
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  rw [metric_self]
  have w (z p : F) : hsNorm (lift19 x y X i p k - lift19 x y X i p z) ≤
      disp (ck x y) X * gap k z := by
    rw [lift19,lift19,section19,section19,act_mul,act_mul (x^i.val * y^p.val) _ _,
      ←map_sub,act_norm,mul_comm]
    exact digits _ _ k z
  let f (z : F) := avg fun p => lift19 x y X i p z
  have h (z) : hsNorm (f k - f z) ≤ disp (ck x y) X * gap k z := hs_avg_sub (w z)
  have t := (hs_avg _).trans (avg_mono h)
  rw [avg_sub,avg_const,avg_mul] at t
  have v : hsNorm (Skew.off x y X i j k) ≤ disp (ck x y) X * 9 :=
    t.trans (mul_le_mul_of_nonneg_left (gap_avg k) (disp_pos _ _))
  exact (pow_le_pow_left₀ (hsNorm_nonneg _) v 2).trans (by
    linarith only [Positive.drift (ck x y) hp hu])

#print axioms cross
end
end MIPStar.Connes.Phase3Obstruction.Tangent
