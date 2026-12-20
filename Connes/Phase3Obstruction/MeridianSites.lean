import Connes.Phase3Obstruction.MeridianShape

/-! Three additional nonzero cells of the checked RootSOS table
supply the commutation of the positive first letter with the
inverse central element. Use the actual Solar charge at time zero. -/
namespace MIPStar.Connes.Phase3Obstruction.Meridian
open AltPort Crown Weighted ConnesSeven Hinge Accel Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 720000
set_option maxRecDepth 16000
variable {d n : ℕ} [NeZero d] {B : Base d} {X : CMatrix d} {q : ℝ}

theorem start (hp : 0 ≤ X) (h : Solar.Paid.first B n X ≤ q^2) :
    shearPrice B X ≤ 576*(11/24*q)^2 := by
  have w := (Solar.Paid.lanes (Solar.Paid.readFirst hp h).1).1
  have z := single_le_sum (s:=univ) (f:=fun t : Fin (n+1) => evaluate (shearPrice B) (heat B.shears t.val X))
    (fun t _ => shearPositive B ((sound_heat B.shears t.val).pos hp)) (mem_univ 0)
  have y := z.trans w
  dsimp only at y
  rw [show heat B.shears ((0:Fin (n+1)).val) X = X from track_zero B n X,evaluate] at y
  linarith only [y]

def cell (a b : UnitaryMatrix d) (X : CMatrix d) (q : ℝ) :=
  hsNorm (act (a*b) X-act (b*a) X)^2 ≤ 220000*q^2

def triple (a b : UnitaryMatrix d) (X : CMatrix d) (q : ℝ) :=
  cell a⁻¹ (ck a b)⁻¹ X q ∧ cell b⁻¹ (ck a b)⁻¹ X q ∧ cell a (ck a b)⁻¹ X q

theorem sites (hp : 0 ≤ X) (hu : X ≤ 1) (h : Solar.Paid.first B n X ≤ q^2) :
    triple B.t B.u X q ∧ triple B.u B.v X q ∧ triple B.v B.t X q := by
  have y := start hp h
  obtain ⟨a,b,c,f,g,k⟩ := Prism.sites hp hu y
  have r := Prism.read hp hu y
  have j := r (6,7) 0 7 (by decide +kernel)
  have l := r (9,8) 3 8 (by decide +kernel)
  have m := r (10,11) 4 11 (by decide +kernel)
  have w : 1040000*(11/24*q)^2 ≤ 220000*q^2 := by linarith only [sq_nonneg q]
  exact ⟨⟨a.trans w,b.trans w,j.trans w⟩,⟨c.trans w,f.trans w,l.trans w⟩,
    ⟨g.trans w,k.trans w,m.trans w⟩⟩

#print axioms sites
end MIPStar.Connes.Phase3Obstruction.Meridian
