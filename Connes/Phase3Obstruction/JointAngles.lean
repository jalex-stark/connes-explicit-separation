import Connes.Phase3Obstruction.JointLines

/-! Combine the joint residual bound with the two one-sided line charges.
The price of a panel is counted once across those two lines. -/
namespace MIPStar.Connes.Phase3Obstruction.Positive
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

theorem three (T : Base d) (i j : Fin 5) (hp : 0 ≤ X) (hu : X ≤ 1) :
    let x := T.H i
    let y := T.H j
    let A := (metric d).dot X (loss x X)
    let B := (metric d).dot X (loss y X)
    let L := (metric d).dot (loss x X + loss y X) (loss x X + loss y X)
    let W := (dot3 (metric d)).dot (Skew.off x y X) (Skew.off x y X)
    (49/64*A + 49/64*B ≤ Skew.factor^2*L + 102*panel T i j X) ∧
    (5/6*A + 2/3*B ≤ Skew.factor^2*L + 102*panel T i j X) ∧
    (63/64*A + 63/64*B ≤ Skew.factor^2*L + 102*panel T i j X + 5*W) := by
  intro x y
  have w := liftJoint T i j hp hu
  dsimp only [remainder] at w
  have a := array_gap (metric d) (lift19 x y X)
  rw [(dot3 (metric d)).add'] at a
  have l := (firstTicket T i j hp hu).1
  have r := (secondTicket T i j hp hu).1
  have e := ticketSum T i j hp
  have h := ticketPos T i j hp 0
  have k := ticketPos T i j hp 1
  obtain ⟨u,b⟩ := Skew.grids (metric d) (lift19 x y X)
  have t := (dot3 (metric d)).pos (Skew.off x y X)
  dsimp only [Skew.off] at t ⊢
  unfold Skew.factor at l r w ⊢
  dsimp only [x,y] at a u b t ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [l,r,w,a,e,h,k]
  · linarith only [l,r,w,u,e,h,k]
  · linarith only [l,r,w,t,b,e,h,k]

theorem drift (x : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    disp x X ^ 2 ≤ 2 * price x 1 X := by
  have h : act (1 : UnitaryMatrix d) X = X := by
    change (1:CMatrix d)*X*star (1:CMatrix d) = X
    simp
  simpa only [disp,h] using conjugation x 1 hp hu

theorem crossPrice (x y : UnitaryMatrix d) (hp : 0 ≤ X) (hu : X ≤ 1) :
    (dot3 (metric d)).dot (Skew.off x y X) (Skew.off x y X) ≤
      648 * price (ck x y) 1 X := by
  apply avg_le
  intro i
  apply avg_le
  intro j
  apply avg_le
  intro k
  rw [metric_self]
  have w (z p : F) : hsNorm (lift19 x y X i p k - lift19 x y X i p z) ≤
      18 * disp (ck x y) X := by
    rw [lift19,lift19,section19,section19,act_mul,act_mul (x^i.val * y^p.val) _ _,
      ←map_sub,act_norm]
    exact Central.digitDist _ _ k z
  have h : hsNorm (Skew.off x y X i j k) ≤ 18 * disp (ck x y) X :=
    Skew.mean_delta (lift19 x y X i) k w
  exact (pow_le_pow_left₀ (hsNorm_nonneg _) h 2).trans (by
    linarith only [drift (ck x y) hp hu])

#print axioms three
#print axioms crossPrice
end
end MIPStar.Connes.Phase3Obstruction.Positive
