import Connes.Phase3Obstruction.TangentLift

/-! Apply the direct transfer to the three kinds of panels. -/
namespace MIPStar.Connes.Phase3Obstruction.Tangent
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000
noncomputable section
variable {d : ℕ} {X : CMatrix d}

theorem transfer (T : Base d) (i j : Fin 5) (hp : 0 ≤ X) (hu : X ≤ 1) {g h z : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (t : let f := lift19 (T.H i) (T.H j) X
         let r := f-P f
         let s := f-Q f
         let b := dot3 (metric d)
         g*b.dot f r + h*b.dot f s ≤ b.dot (r+s) (r+s) + z) :
    let x := loss (T.H i) X
    let y := loss (T.H j) X
    let b := metric d
    (33*g - (h-g+g^2))*b.dot x x + (33*h - (g-h+h^2))*b.dot y y ≤
      (33+(2-g-h))*b.dot (x+y) (x+y) + 33*(35*panel T i j X+z) := by
  intro x y b
  let f := lift19 (T.H i) (T.H j) X
  let v := lift19 (T.H i) (T.H j)
  have e (Z : CMatrix d) : (dot3 b).dot (v Z) (v Z) = b.dot Z Z := by
    simp only [b,v,dot3_eq,lift19,act_dot,avg_const]
  have a : v x + v y = v (x+y) := by
    funext k l m
    simp only [v,Pi.add_apply,lift19,map_add]
  have t' := pair (dot3 b) (v x) (v y) (f-P f) (f-Q f) hg hh
    (z:=z) (by rw [(P_proj b).residual,(Q_proj b).residual]; exact t) (charges T i j hp hu)
  rwa [a,e,e,e] at t'

theorem three (T : Base d) (i j : Fin 5) (hp : 0 ≤ X) (hu : X ≤ 1) :
    let x := loss (T.H i) X
    let y := loss (T.H j) X
    let A := (metric d).dot x x
    let B := (metric d).dot y y
    let L := (metric d).dot (x+y) (x+y)
    let W := (dot3 (metric d)).dot (Skew.off (T.H i) (T.H j) X) (Skew.off (T.H i) (T.H j) X)
    (737/1000*A + 737/1000*B ≤ L + 35*panel T i j X) ∧
    (815/1000*A + 634/1000*B ≤ L + 35*panel T i j X) ∧
    (954/1000*A + 954/1000*B ≤ L + 35*panel T i j X + 4*W) := by
  intro x y
  let f := lift19 (T.H i) (T.H j) X
  have u := transfer T i j hp hu (g:=49/64) (h:=49/64) (z:=0) (by norm_num) (by norm_num)
    (by
      have t := array_gap (metric d) f
      rw [(dot3 (metric d)).add',mul_add] at t
      exact t.trans_eq (add_zero _).symm)
  have r := transfer T i j hp hu (g:=27/32) (h:=53/80) (z:=0) (by norm_num) (by norm_num)
    ((Steep.grids (metric d) f).trans_eq (add_zero _).symm)
  have s := transfer T i j hp hu (g:=63/64) (h:=63/64) (by norm_num) (by norm_num)
    (Skew.grids (metric d) f).2
  have p := panel_pos T hp i j
  have l := (metric d).pos x
  have m := (metric d).pos y
  have w := (dot3 (metric d)).pos (Q f-Z (Q f))
  dsimp only [Skew.off,x,y,f] at u r s l m w ⊢
  refine ⟨?_,?_,?_⟩
  · linarith only [u,l,m,p]
  · linarith only [r,l,m,p]
  · linarith only [s,l,m,p,w]

#print axioms three
end
end MIPStar.Connes.Phase3Obstruction.Tangent
