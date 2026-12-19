import Connes.Phase3Obstruction.FlintGrid

/-! Adapt the prices of OrientedResidual for the two separate
squared losses in the uniform chart. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open Crown Crown.Grid ConnesSeven AltPort Residue Finset
open Oriented (Chart all xSq ySq pairPrice pairMeanEq)
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
variable {d : ℕ} {a b x y : UnitaryMatrix d} {δ : ℝ} {X : CMatrix d}
variable {c : F → F → F → ℝ} {t : F → F → ℝ}

theorem charges (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1) :
    let f := lift19 a b X
    let u := lift19 a b (loss x X) - (f-P f)
    let v := lift19 a b (loss y X) - (f-Q f)
    (dot3 (metric d)).dot u u ≤ δ^2 * all c ∧
      (dot3 (metric d)).dot v v ≤ δ^2 * all (fun _ => t) := by
  intro f u v
  constructor
  · have e : δ^2*all c = Accel.cube (fun _ j k => δ^2*pairPrice c j k) := by
      simp only [Accel.cube,avg_mul,avg_const,pairMeanEq]
    rw [e,dot3_eq]
    apply avg_mono
    intro i
    apply avg_mono
    intro j
    apply avg_mono
    intro k
    have hu : u i j k = -(lift19 a b (cyclic x X) i j k - P f i j k) := by
      simp only [u,f,Pi.sub_apply,lift19,loss,map_sub]
      abel
    rw [metric_self,hu,hsNorm_neg]
    exact xSq p hx i j k
  · have e : δ^2*all (fun _ => t) = Accel.cube (fun _ _ k => δ^2*avg (fun n => t k n^2)) := by
      simp only [Accel.cube,all,avg_mul,avg_const]
    rw [e,dot3_eq]
    apply avg_mono
    intro i
    apply avg_mono
    intro j
    apply avg_mono
    intro k
    have hv : v i j k = -(lift19 a b (cyclic y X) i j k - Q f i j k) := by
      simp only [v,f,Pi.sub_apply,lift19,loss,map_sub]
      abel
    rw [metric_self,hv,hsNorm_neg]
    exact ySq p hx i j k

theorem transfer (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1) {g h z : ℝ}
    (hg : 0 ≤ g) (hh : 0 ≤ h)
    (t₁ : let f := lift19 a b X
          let r := f-P f
          let s := f-Q f
          let m := dot3 (metric d)
          g*m.dot f r + h*m.dot f s ≤ m.dot (r+s) (r+s) + z) :
    let l := loss x X
    let r := loss y X
    let m := metric d
    (factor g h*g-(g+h-g*h)/85)*m.dot l l + (factor g h*h-(g+h-g*h)/27)*m.dot r r ≤
      factor g h*m.dot (l+r) (l+r) + (29*(δ^2*all c)+87*(δ^2*all (fun _ => t))+z) := by
  intro l r m
  let f := lift19 a b X
  let v := lift19 a b
  have e (Z : CMatrix d) : (dot3 m).dot (v Z) (v Z) = m.dot Z Z := by
    simp only [m,v,dot3_eq,lift19,act_dot,avg_const]
  have s : v l + v r = v (l+r) := by
    funext i j k
    simp only [v,Pi.add_apply,lift19,map_add]
  have u := pair (dot3 m) (v l) (v r) (f-P f) (f-Q f) hg hh
    (z:=z) (by rw [(P_proj m).residual,(Q_proj m).residual]; exact t₁) (charges p hx).1 (charges p hx).2
  rwa [s,e,e,e] at u

theorem flatTransfer (p : Chart a b x y δ c t) (hx : matrixOpNorm X ≤ 1) {z : ℝ}
    (t₁ : let f := lift19 a b X
          let r := f-P f
          let s := f-Q f
          let m := dot3 (metric d)
          999/1000*m.dot f r + 999/1000*m.dot f s ≤ m.dot (r+s) (r+s) + z) :
    let l := loss x X
    let r := loss y X
    let m := metric d
    9923/10000*m.dot l l + 9923/10000*m.dot r r ≤
      m.dot (l+r) (l+r) + (152*(δ^2*all c+δ^2*all (fun _ => t))+z) := by
  intro l r m
  let f := lift19 a b X
  let v := lift19 a b
  have e (Z : CMatrix d) : (dot3 m).dot (v Z) (v Z) = m.dot Z Z := by
    simp only [m,v,dot3_eq,lift19,act_dot,avg_const]
  have s : v l + v r = v (l+r) := by
    funext i j k
    simp only [v,Pi.add_apply,lift19,map_add]
  have u := flatPair (dot3 m) (v l) (v r) (f-P f) (f-Q f)
    (z:=z) (by rw [(P_proj m).residual,(Q_proj m).residual]; exact t₁) (charges p hx).1 (charges p hx).2
  rwa [s,e,e,e] at u

#print axioms transfer
#print axioms flatTransfer
end
end MIPStar.Connes.Phase3Obstruction.Flint
