import Connes.Phase3Obstruction.DawnPair

/-! The right-y chart and the one-sided prices give three angles,
one for the first pair, one for the six mixed pairs and one for
the commuting pairs. In the last case erase the central coordinate. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn
open Crown Crown.Grid AltPort FiveSharp Weighted Accel ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
variable {d : ℕ} {X : CMatrix d}

def flatPrefix (x : UnitaryMatrix d) : Prefix d := fun i _ => x^i.val

variable (c : Prefix d) (x y : UnitaryMatrix d)

theorem transfer (hp : 0 ≤ X) (hu : X ≤ 1) {g h u v : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (lp : 0 < u) (rp : 0 < v)
    (t : let f := chart c y X
         let r := f-P f
         let s := f-Q f
         let b := dot3 (metric d)
         g*b.dot f r + h*b.dot f s ≤ b.dot (r+s) (r+s)) :
    let a := loss x X
    let b := loss y X
    let k := metric d
    (factor g h u v*g-(g+h-g*h)*v)*k.dot a a + (factor g h u v*h-(g+h-g*h)*u)*k.dot b b ≤
      factor g h u v*k.dot (a+b) (a+b) +
        ((1/u+2)*gridPrice c x y X+(1/v+2)*(1/2 * price (y^19) 1 X)) := by
  intro a b k
  let f := chart c y X
  let w := chart c y
  have e (Z : CMatrix d) : (dot3 k).dot (w Z) (w Z) = k.dot Z Z := by
    simp only [k,w,dot3_eq,chart,act_dot,avg_const]
  have m : w a + w b = w (a+b) := by
    funext i j l
    simp only [w,Pi.add_apply,chart,map_add]
  have t' := pair (dot3 k) (w a) (w b) (f-P f) (f-Q f) hg hh lp rp
    (by rw [(P_proj k).residual,(Q_proj k).residual]; exact t) (left c x y hp hu) (right c y hp hu)
  rwa [m,e,e,e] at t'

def angle (x y : UnitaryMatrix d) (X : CMatrix d) (g h r : ℝ) : Prop :=
  let a := loss x X
  let b := loss y X
  let k := metric d
  g*k.dot a a + h*k.dot b b ≤ k.dot (a+b) (a+b) + r

theorem fixed (hp : 0 ≤ X) (hu : X ≤ 1) :
    angle x y X (7138/10000) (7138/10000) (20*gridPrice c x y X+51*price (y^19) 1 X) := by
  have t := transfer c x y hp hu (g:=49/64) (h:=49/64) (u:=1/18) (v:=1/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have t := array_gap (metric d) (chart c y X)
      rw [(dot3 (metric d)).add',mul_add] at t
      exact t)
  dsimp only [angle,factor] at t ⊢
  linarith only [t,(metric d).pos (loss x X),(metric d).pos (loss y X),
    gridPos c x y hp,show 0 ≤ price (y^19) 1 X from probe_pos (y^19,1) hp]

theorem mixed (hp : 0 ≤ X) (hu : X ≤ 1) :
    angle x y X (8205/10000) (6181/10000) (15*gridPrice c x y X+51*price (y^19) 1 X) := by
  have t := transfer c x y hp hu (g:=830/1000) (h:=690/1000) (u:=1/13) (v:=1/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (grids (metric d) (chart c y X))
  dsimp only [angle,factor] at t ⊢
  linarith only [t,(metric d).pos (loss x X),(metric d).pos (loss y X),
    gridPos c x y hp,show 0 ≤ price (y^19) 1 X from probe_pos (y^19,1) hp]

theorem flat (hp : 0 ≤ X) (hu : X ≤ 1) :
    angle x y X (9703/10000) (9703/10000) (37*gridPrice (flatPrefix x) x y X+19*price (y^19) 1 X) := by
  let f := chart (flatPrefix x) y X
  have eq : Z (Q f) = Q f := by
    funext i j k
    rw [Z_eval,show Q f i j = fun _ => Q f i j k from rfl,avg_const]
  have t := transfer (flatPrefix x) x y hp hu (g:=999/1000) (h:=999/1000) (u:=1/35) (v:=1/35)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have m := (Flint.grids (metric d) f).2
      rw [eq,sub_self,show (dot3 (metric d)).dot 0 0 = 0 by simp only [dot3_eq,Pi.zero_apply,metric_self,hsNorm_zero,zero_pow (by decide : (2:ℕ)≠0),avg_const]] at m
      simpa only [mul_zero,add_zero] using m)
  dsimp only [angle,factor] at t ⊢
  linarith only [t,(metric d).pos (loss x X),(metric d).pos (loss y X),
    gridPos (flatPrefix x) x y hp,show 0 ≤ price (y^19) 1 X from probe_pos (y^19,1) hp]

#print axioms fixed
#print axioms mixed
#print axioms flat
end
end MIPStar.Connes.Phase3Obstruction.Dawn
