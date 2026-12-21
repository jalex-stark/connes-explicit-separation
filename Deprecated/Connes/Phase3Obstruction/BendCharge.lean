import Deprecated.Connes.Phase3Obstruction.BendPair

/-! Adapt the prices of OrientedResidual for the two separate
squared losses in the uniform chart. -/
namespace MIPStar.Connes.Phase3Obstruction.Bend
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
    (dot3 (metric d)).dot u u + (dot3 (metric d)).dot v v ≤
      δ^2 * all c + δ^2 * all (fun _ => t) := by
  intro f u v
  let fee := fun (_ j k : F) => δ^2*pairPrice c j k + δ^2*avg (fun n => t k n^2)
  have e : Accel.cube fee = δ^2*all c + δ^2*all (fun _ => t) := by
    simp only [Accel.cube,fee,avg_add,avg_mul,avg_const,pairMeanEq]
    rw [show all (fun _ => t) = avg (fun k => avg (fun n => t k n^2)) by
      unfold all;rw [avg_const]]
  rw [←e,dot3_eq,dot3_eq,←avg_add]
  apply avg_mono
  intro i
  rw [←avg_add]
  apply avg_mono
  intro j
  rw [←avg_add]
  apply avg_mono
  intro k
  have hu : u i j k = -(lift19 a b (cyclic x X) i j k - P f i j k) := by
    simp only [u,f,Pi.sub_apply,lift19,loss,map_sub]
    abel
  have hv : v i j k = -(lift19 a b (cyclic y X) i j k - Q f i j k) := by
    simp only [v,f,Pi.sub_apply,lift19,loss,map_sub]
    abel
  rw [metric_self,metric_self,hu,hv,hsNorm_neg,hsNorm_neg]
  exact add_le_add (xSq p hx i j k) (ySq p hx i j k)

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
    (72*g - (h-g+g^2))*m.dot l l + (72*h - (g-h+h^2))*m.dot r r ≤
      (72+(2-g-h))*m.dot (l+r) (l+r) + 72*(74*(δ^2*all c+δ^2*all (fun _ => t))+z) := by
  intro l r m
  let f := lift19 a b X
  let v := lift19 a b
  have e (Z : CMatrix d) : (dot3 m).dot (v Z) (v Z) = m.dot Z Z := by
    simp only [m,v,dot3_eq,lift19,act_dot,avg_const]
  have s : v l + v r = v (l+r) := by
    funext i j k
    simp only [v,Pi.add_apply,lift19,map_add]
  have u := pair (dot3 m) (v l) (v r) (f-P f) (f-Q f) hg hh
    (z:=z) (by rw [(P_proj m).residual,(Q_proj m).residual]; exact t₁) (charges p hx)
  rwa [s,e,e,e] at u

#print axioms transfer
end
end MIPStar.Connes.Phase3Obstruction.Bend
