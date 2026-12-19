import Connes.Phase3Obstruction.SharpJoint

/-! Combine the joint residual bound with the two one-sided line charges.
The price of a panel is counted once across those two lines. -/
namespace MIPStar.Connes.Phase3Obstruction.Sharp
open Positive (ticketSum ticketPos remainder)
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
    (49/64*A + 49/64*B ≤ factor^2*L + 197*panel T i j X) ∧
    (27/32*A + 53/80*B ≤ factor^2*L + 197*panel T i j X) ∧
    (63/64*A + 63/64*B ≤ factor^2*L + 197*panel T i j X + 5*W) := by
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
  have u := Steep.grids (metric d) (lift19 x y X)
  have b := (Skew.grids (metric d) (lift19 x y X)).2
  have t := (dot3 (metric d)).pos (Skew.off x y X)
  dsimp only [Skew.off] at t ⊢
  unfold factor at l r w ⊢
  dsimp only [x,y] at a u b t ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [l,r,w,a,e,h,k]
  · linarith only [l,r,w,u,e,h,k]
  · linarith only [l,r,w,t,b,e,h,k]

#print axioms three
end
end MIPStar.Connes.Phase3Obstruction.Sharp
