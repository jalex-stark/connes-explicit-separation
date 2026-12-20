import Connes.Phase3Obstruction.DawnFlat

/-! Both short exponents have second moment thirty. -/
namespace MIPStar.Connes.Phase3Obstruction.Dawn.Slide
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel Finset Hinge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def flatValue (e μ o : ℝ) (j : F) :=
  let T := flatBase μ o
  let l := flatStep e μ j
  30*l^2+2*T*(90/19)*l+T^2

def flatMean (e μ o : ℝ) :=
  let T := flatBase μ o
  let c := e+6*μ
  30*(30*c^2+2*c*(2*μ)*(90/19)+(2*μ)^2)+2*T*(90/19)*(c*(90/19)+2*μ)+T^2

theorem flatExact (e μ o : ℝ) : avg (fun j => flatValue e μ o j) = flatMean e μ o := by
  unfold flatValue flatStep flatMean
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,Oriented.arcSq,avg_add,avg_mul,arcMean,avg_const]

variable {d : ℕ} {D X : CMatrix d} {B : Base d} {o μ e L : ℝ} {r s : Fin 5}

theorem flatPanel (q : Fare.RateAt D X L (11/10) 44)
    (dx : disp (B.H r) D ≤ μ) (dy : disp (B.H s) D ≤ μ)
    (ox : WeightedNear D o (B.H r^19) 1) (oy : WeightedNear D o (B.H s^19) 1)
    (f : WeightedNear D e (ck (B.H r) (B.H s)) 1) :
    planar B r s X ≤ 11/5*flatMean e μ o+88*L := by
  rw [planar,evalGrid]
  apply avg_le
  intro i
  have t (j : F) : avg (fun k => avg (fun n => edge (flatPrefix (B.H r)) (B.H r) (B.H s) i j k n X)) ≤
      11/5*flatValue e μ o j+88*L := by
    apply avg_le
    intro k
    have m (n : F) : edge (flatPrefix (B.H r)) (B.H r) (B.H s) i j k n X ≤
        11/5*(flatStep e μ j*arc n+flatBase μ o)^2+88*L := by
      obtain ⟨g₁,g₂⟩ := flatBoth dx dy ox oy f n i j
      rw [edge,LinearMap.add_apply]
      exact (add_le_add (q g₁) (q g₂)).trans_eq (by ring)
    apply (avg_mono m).trans_eq
    rw [avg_add,avg_mul,avg_const,Oriented.arcSq]
    unfold flatValue
    ring
  apply (avg_mono t).trans_eq
  rw [avg_add,avg_mul,avg_const,flatExact]

#print axioms flatPanel
end
end MIPStar.Connes.Phase3Obstruction.Dawn.Slide
