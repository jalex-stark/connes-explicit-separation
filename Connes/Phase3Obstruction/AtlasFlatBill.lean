import Connes.Phase3Obstruction.AtlasFlat

/-! Average the two orientations of the flat panels. The central
commutator and the displacement receive separate charges. -/
namespace MIPStar.Connes.Phase3Obstruction.Atlas
open Crown Crown.Grid AltPort ConnesSeven FiveSharp Weighted Accel Finset Hinge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def flatValue (e μ o : ℝ) (j : F) :=
  let T := flatBase e μ o
  let l := flatStep e μ j
  30*l^2 + 2*T*(90/19)*l + 2*T^2

def flatMean (e μ o : ℝ) :=
  let T := flatBase e μ o
  30*second 0 (e+6*μ) (2*μ)+2*T*(90/19)*first 0 (e+6*μ) (2*μ)+2*T^2

theorem flatExact (e μ o : ℝ) : avg (fun j => flatValue e μ o j) = flatMean e μ o := by
  have v (j : F) : flatStep e μ j = 0*(j.val:ℝ)^2+(e+6*μ)*j.val+2*μ := by
    unfold flatStep
    ring
  simp only [flatValue,v]
  rw [avg_add,avg_add,avg_mul,avg_mul,avg_const,(moments _ _ _).2,(moments _ _ _).1]
  rfl

variable {d : ℕ} {D X : CMatrix d} {B : Base d} {o μ e L : ℝ} {r s : Fin 5}

theorem flatPanel (q : Fare.RateAt D X L (11/10) 44)
    (dx : disp (B.H r) D ≤ μ) (dy : disp (B.H s) D ≤ μ)
    (ox : WeightedNear D o (B.H r^19) 1) (oy : WeightedNear D o (B.H s^19) 1)
    (f : WeightedNear D e (ck (B.H r) (B.H s)) 1) :
    panel B r s X ≤ 11/5*flatMean e μ o+176*L := by
  rw [eval_panel]
  apply avg_le
  intro i
  have t (j : F) : avg (fun k => avg (fun n => lane B r s i j k n X)) ≤
      11/5*flatValue e μ o j+176*L := by
    apply avg_le
    intro k
    have m (n : F) : lane B r s i j k n X ≤
        11/5*((flatStep e μ j*arc n+flatBase e μ o)^2+flatBase e μ o^2)+176*L := by
      obtain ⟨g₁,g₂,g₃,g₄⟩ := flatBounds dx dy ox oy f n i j k
      rw [lane,LinearMap.sum_apply]
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty,sum_empty,add_zero]
      exact (add_le_add (q g₁) (add_le_add (q g₂) (add_le_add (q g₃) (q g₄)))).trans_eq (by ring)
    apply (avg_mono m).trans_eq
    rw [avg_add,avg_mul,avg_add,avg_const,avg_const,Oriented.arcSq]
    unfold flatValue
    ring
  apply (avg_mono t).trans_eq
  rw [avg_add,avg_mul,avg_const,flatExact]

#print axioms flatPanel
end
end MIPStar.Connes.Phase3Obstruction.Atlas
