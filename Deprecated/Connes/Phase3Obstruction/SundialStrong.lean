import Deprecated.Connes.Phase3Obstruction.SundialSix
import Deprecated.Connes.Phase3Obstruction.SolarResult

/-! Apply Lens.Match.join to the two halves of each nested
commutator, using the joint lamp cost from RayCorner. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
open Ray (Good)
open Lens AltPort Crown Weighted FiveSharp Matrix ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {P : CMatrix d} [NeZero P.rank]
  {F : Matrix (Fin d) (Fin P.rank) ℂ} {B : Base d} {U : Six P.rank}
  {α β γ i j r s : ℝ}

theorem commutator {x z : UnitaryMatrix d} {y w : UnitaryMatrix P.rank} {k l : ℝ}
    (a : Match P F x y i k) (b : Match P F z w j l) (hr : 0 ≤ r)
    (hm : (i+j)^2 ≤ 13/20*r^2) (hk : k+l ≤ 3/20*r^2)
    (h : WeightedNear P (3/8*(r*hsNorm P)) (ck x z) 1) :
    Near (3/8*(17/5*r)) (ck y w) 1 := by
  have m : (i+j)*r ≤ 81/100*r^2 := by
    linarith only [hm,sq_nonneg (i+j-4/5*r),sq_nonneg r]
  rw [← mul_assoc] at h
  apply (a.mul b).join (b.mul a).inv (by positivity) (by positivity) h
  linarith only [hm,hk,m,sq_nonneg r]

theorem assembled (rot : Match P F B.r U.r α (α^2)) (t : Match P F B.t U.t β (β^2))
    (c : Match P F B.c U.c γ (γ^2)) (a : Match P F B.a U.a i (i^2))
    (b : Match P F B.b U.b j (j^2)) (z : Lift F B.z U.z s)
    (hr : 0 ≤ r) (hs : r ≤ s) (sum : 256*α^2 + β^2 + 80*(γ^2+i^2+j^2) ≤ 4*r^2)
    (g : Good B P (3/8*(r * hsNorm P))) : U.Inputs (9/2*(17/5*r)) (64*s) ∧ Refined U (17/5*r) := by
  have h := Ray.assembled rot t c a b z hr hs sum
    (g.mono (by linarith only [mul_nonneg hr (hsNorm_nonneg P)]))
  have lam : γ^2+i^2+j^2 ≤ 1/20*r^2 := by linarith only [sum,sq_nonneg α,sq_nonneg β]
  have pair {u v : ℝ} (p : u^2+v^2 ≤ 1/20*r^2) :
      (2*(u+v)+u)^2 ≤ 13/20*r^2 ∧ 2*(u^2+v^2)+u^2 ≤ 3/20*r^2 := by
    constructor <;> linarith only [p,sq_nonneg (2*u-3*v),sq_nonneg v]
  have xy := pair (u:=i) (v:=j) (by linarith only [lam,sq_nonneg γ])
  have yx := pair (u:=j) (v:=i) (by linarith only [lam,sq_nonneg γ])
  have zx := pair (u:=γ) (v:=i) (by linarith only [lam,sq_nonneg j])
  have xz := pair (u:=i) (v:=γ) (by linarith only [lam,sq_nonneg j])
  have yz := pair (u:=j) (v:=γ) (by linarith only [lam,sq_nonneg i])
  have zy := pair (u:=γ) (v:=j) (by linarith only [lam,sq_nonneg i])
  refine ⟨h.1,h.2,?_,?_,?_,?_,?_,?_⟩
  · exact commutator (a.ck b) a hr (by linarith only [xy.1]) (by linarith only [xy.2]) (g.all 7)
  · exact commutator (a.ck b) b hr (by linarith only [yx.1]) (by linarith only [yx.2]) (g.all 8)
  · exact commutator (c.ck a) a hr (by linarith only [xz.1]) (by linarith only [xz.2]) (g.all 9)
  · exact commutator (c.ck a) c hr (by linarith only [zx.1]) (by linarith only [zx.2]) (g.all 10)
  · exact commutator (b.ck c) c hr (by linarith only [zy.1]) (by linarith only [zy.2]) (g.all 11)
  · exact commutator (b.ck c) b hr (by linarith only [yz.1]) (by linarith only [yz.2]) (g.all 12)

end MIPStar.Connes.Phase3Obstruction.Sundial
