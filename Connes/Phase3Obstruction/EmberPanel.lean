import Connes.Phase3Obstruction.EmberRates

/-! Apply the cyclic comparison from DawnAxis and the horizontal argument of OrientedResidual to any right-y section, without a positivity requirement on the test matrix. -/
namespace MIPStar.Connes.Phase3Obstruction.Ember
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven Residue Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Dawn (Prefix word chart lineY angle factor flatPrefix)
open Oriented (pairMeanEq pairPrice all)
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
variable {d : ℕ} {c : Prefix d} {x y z : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {p : F → F → F → ℝ}

def Edge (c : Prefix d) (x y : UnitaryMatrix d) (p : F → F → F → ℝ) :=
  ∀ i j k n : F, Near (p j k n/2) (word c y i j k*x^n.val) (word c y (i+n) j (k-n*j))

theorem xSq (h : Edge c x y p) (hx : matrixOpNorm X ≤ 1) (i j k : F) :
    hsNorm (chart c y (cyclic x X) i j k - P (chart c y X) i j k)^2 ≤ pairPrice p j k := by
  rw [chart, cyclic, act_scale, map_add, act_avg, act_avg,pairPrice]
  apply Oriented.halfSquare
  · rw [←P_shift]
    have u (n : F) := (h i j k n).action hx
    apply le_trans (b:=(1:ℝ)^2*avg (fun n => p j k n^2)) _ (by norm_num)
    apply Oriented.squareMean
    intro n
    rw [←act_mul, chart]
    exact (u n).trans_eq (by ring)
  · rw [←P_inv]
    apply le_trans (b:=(1:ℝ)^2*avg (fun n => p j (k+n*j) n^2)) _ (by norm_num)
    apply Oriented.squareMean
    intro n
    rw [←act_mul,chart]
    have m := (h (i-n) j (k+n*j) n).symm.right (x^n.val)⁻¹
    rw [sub_add_cancel,add_sub_cancel_right,mul_inv_cancel_right] at m
    exact (m.action hx).trans_eq (by ring)

theorem left (h : Edge c x y p) (hx : matrixOpNorm X ≤ 1) :
    let f := chart c y X
    let u := chart c y (loss x X) - (f-P f)
    (dot3 (metric d)).dot u u ≤ all p := by
  intro f u
  have e : all p = Accel.cube (fun _ j k => pairPrice p j k) := by
    simp only [Accel.cube,avg_const,pairMeanEq]
  rw [e,dot3_eq]
  apply avg_mono
  intro i
  apply avg_mono
  intro j
  apply avg_mono
  intro k
  have hu : u i j k = -(chart c y (cyclic x X) i j k - P f i j k) := by
    simp only [u,f,Pi.sub_apply,chart,loss,map_sub]
    abel
  rw [metric_self,hu,hsNorm_neg]
  exact xSq h hx i j k

theorem right (c : Prefix d) (h : Near δ (y^19) 1) (hx : matrixOpNorm X ≤ 1) :
    let f := chart c y X
    let u := chart c y (loss y X) - (f-Q f)
    (dot3 (metric d)).dot u u ≤ δ^2 := by
  intro f u
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  have e : u i j k = -act (c i k)
      (act (y^j.val) (cyclic y X) - avg (fun n => act (y^n.val) X)) := by
    change chart c y (loss y X) i j k - (f i j k-Q f i j k) = _
    simp only [Q_eval,f,chart,word,act_mul,loss,map_sub,act_avg]
    abel
  rw [metric_self,e,hsNorm_neg,act_norm]
  have z := disp_pow y 0 X
  rw [pow_zero,Nat.cast_zero,zero_mul] at z
  exact pow_le_pow_left₀ (hsNorm_nonneg _) ((lineY y X j).trans (by linarith only [h.disp hx,z])) 2

#print axioms left
#print axioms right

end
end MIPStar.Connes.Phase3Obstruction.Ember
