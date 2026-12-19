import Connes.Phase3Obstruction.FourSlots

/-!
The sum of the two lifted residuals is minus half the average
of the four translated errors. Use this identity before paying for
the squared norm, as opposed to bounding four differences separately.
-/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 780000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

def remainder (x y : UnitaryMatrix d) (X : CMatrix d) :=
  lift19 x y X - P (lift19 x y X) + (lift19 x y X - Q (lift19 x y X))

theorem residualEq (B : Base d) (a b : Fin 5) (i j k : F) (X : CMatrix d) :
    let x := B.H a
    let y := B.H b
    lift19 x y (loss x X + loss y X) i j k - remainder x y X i j k =
      (-(1/2):ℝ) • avg (fun n => four B a b i j k n X) := by
  intro x y
  let f := lift19 x y X
  let u := section19 x y i j k
  have e (n : F) : four B a b i j k n X =
      (act u (act (x^n.val) X) - f (i+n) j (k-n*j)) +
      (act u (act (x^n.val)⁻¹ X) - f (i-n) j (k+n*j)) +
      ((act u (act (y^n.val) X) - f i (j+n) k) +
      (act u (act (y^n.val)⁻¹ X) - f i (j-n) k)) := by
    simp only [← act_mul]
    rfl
  simp only [e,avg_add,avg_sub,P_shift,Q_shift,P_inv,Q_inv]
  change act u (loss x X + loss y X) -
    (act u X - P f i j k + (act u X - Q f i j k)) = _
  simp only [loss,cyclic,map_add,map_sub,act_scale,act_avg]
  module

theorem residualJoint (B : Base d) (a b : Fin 5) (i j k : F) (hp : 0 ≤ X) (hu : X ≤ 1) :
    let x := B.H a
    let y := B.H b
    hsNorm (lift19 x y (loss x X + loss y X) i j k - remainder x y X i j k) ^ 2 ≤
      2 * avg (fun n => lane B a b i j k n X) := by
  dsimp only
  rw [residualEq,hs_scale,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow]
  linarith only [meanOfFour B a b i j k hp hu]

theorem liftJoint (B : Base d) (a b : Fin 5) (hp : 0 ≤ X) (hu : X ≤ 1) :
    let x := B.H a
    let y := B.H b
    let R := remainder x y X
    let W := loss x X + loss y X
    (dot3 (metric d)).dot R R ≤ Skew.factor * (metric d).dot W W + 66 * panel B a b X := by
  intro x y R W
  let c := fun i j k => 2 * avg (fun n => lane B a b i j k n X)
  have h (i j k : F) : Central.Linked (c i j k) ((metric d).dot W W)
      ((metric d).dot (R i j k) (R i j k)) := by
    have t := Skew.link_sq (show hsNorm (lift19 x y W i j k - R i j k) ≤
        hsNorm (lift19 x y W i j k - R i j k) from le_rfl)
    have g := Central.of_link t (residualJoint B a b i j k hp hu)
    simpa only [lift19,act_dot] using g
  have u := (Central.linked_cube h).2
  have e : Accel.cube c = 2 * panel B a b X := by
    simp only [Accel.cube,c,eval_panel,avg_mul]
  rw [e] at u
  linarith only [u]

#print axioms liftJoint
end
end MIPStar.Connes.Phase3Obstruction.Positive
