import Connes.Phase3Obstruction.EmberPanel

/-! Separate the two Young coefficients, using DawnPair and DawnAngles. -/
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

theorem transfer (e₀ : Edge c x y p) (hy : Near δ (y^19) 1) (hx : matrixOpNorm X ≤ 1) {g h u v : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (lp : 0 < u) (rp : 0 < v)
    (t : let f := chart c y X
         let r := f-P f
         let s := f-Q f
         let b := dot3 (metric d)
         g*b.dot f r + h*b.dot f s ≤ b.dot (r+s) (r+s)) :
    let a := loss x X
    let b := loss y X
    let k := metric d
    (Dawn.factor g h u v*g-(g+h-g*h)*v)*k.dot a a + (Dawn.factor g h u v*h-(g+h-g*h)*u)*k.dot b b ≤
      Dawn.factor g h u v*k.dot (a+b) (a+b) +
        ((1/u+2)*all p+(1/v+2)*δ^2) := by
  intro a b k
  let f := chart c y X
  let w := chart c y
  have e (Z : CMatrix d) : (dot3 k).dot (w Z) (w Z) = k.dot Z Z := by
    simp only [k,w,dot3_eq,chart,act_dot,avg_const]
  have m : w a + w b = w (a+b) := by
    funext i j l
    simp only [w,Pi.add_apply,chart,map_add]
  have t' := Dawn.pair (dot3 k) (w a) (w b) (f-P f) (f-Q f) hg hh lp rp
    (by rw [(P_proj k).residual,(Q_proj k).residual]; exact t) (left e₀ hx) (right c hy hx)
  rwa [m,e,e,e] at t'

#print axioms transfer

end
end MIPStar.Connes.Phase3Obstruction.Ember
