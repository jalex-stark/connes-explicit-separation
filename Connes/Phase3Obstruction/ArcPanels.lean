import Connes.Phase3Obstruction.ArcTransfer

/-! Apply Arc.priced to the horizontal tests from DawnPanelRate.
Keep a free weight for the nonflat panels. Use weight one in DawnFlatRate. -/
namespace MIPStar.Connes.Phase3Obstruction.Arc
open AltPort Crown Crown.Grid Weighted FiveSharp Accel Finset Hinge ConnesSeven Dawn Dawn.Slide
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
variable {d : ℕ} {D X : CMatrix d} {x y z : UnitaryMatrix d} {a b v h o μ δ L j₀ : ℝ}

structure Twin (D X : CMatrix d) (j L : ℝ) : Prop where
  pos : 1 ≤ j
  base : Fare.RateAt D X L 2 4
  panel : Fare.RateAt D X L (1+1/j) (2*j+2)
  plain : Rate D X (L/2)

theorem plain {F : Chan d} (h : Mixed F) (hd : IsSelfAdjoint D) (hl : pot D (F D) ≤ L) :
    Rate D (F (D^2)) (L/2) := by
  intro x y e t
  linarith only [priced h hd hl (by norm_num : (1:ℝ) ≤ 1) t]

theorem twin {F : Chan d} (hj : 1 ≤ j₀) (h : Mixed F) (hd : IsSelfAdjoint D) (hl : pot D (F D) ≤ L) :
    Twin D (F (D^2)) j₀ L := by
  refine ⟨hj,?_,priced h hd hl hj,plain h hd hl⟩
  intro x y e t
  linarith only [priced h hd hl (by norm_num : (1:ℝ) ≤ 1) t]

theorem panelRate (t₀ : Twin D X j₀ L)
    (p : ModelAt D x y z a b v h o μ δ) (dx : disp x D ≤ μ)
    (ox : WeightedNear D o (x^19) 1) :
    gridPrice (head z y) x y X ≤ (2+2/j₀)*charge a b v h o μ δ+(4*j₀+4)*L := by
  let t (n j k : F) := Dawn.Slide.fee a b v h o μ δ n j k^2
  have u (i j k n : F) :
      edge (head z y) x y i j k n X ≤ (1+1/j₀)*(t n j k+t n j (k+n*j))+(4*j₀+4)*L := by
    obtain ⟨l,r⟩ := Dawn.Slide.both p dx ox n i j k
    rw [edge,LinearMap.add_apply]
    exact (add_le_add (t₀.panel l) (t₀.panel r)).trans_eq (by unfold t;ring)
  have m (i j : F) :
      avg (fun k => avg (fun n => edge (head z y) x y i j k n X)) ≤
        (2+2/j₀)*avg (fun k => avg (fun n => t n j k))+(4*j₀+4)*L := by
    have e (n : F) : avg (fun k => t n j (k+n*j)) = avg (t n j) :=
      avg_equiv (Equiv.addRight (n*j)) (t n j)
    have v (n : F) : avg (fun k => edge (head z y) x y i j k n X) ≤
        (2+2/j₀)*avg (t n j)+(4*j₀+4)*L := by
      apply (avg_mono (fun k => u i j k n)).trans_eq
      rw [avg_add,avg_const,avg_mul,avg_add,e]
      ring
    have g := avg_mono v
    rw [avg_add,avg_mul,avg_const] at g
    rw [avg_comm,avg_comm (fun k n => t n j k)]
    exact g
  have hp : 0 < j₀ := by linarith only [t₀.pos]
  rw [evalGrid]
  apply avg_le
  intro i
  apply (avg_mono (m i)).trans
  rw [avg_add,avg_mul,avg_const]
  exact add_le_add (mul_le_mul_of_nonneg_left (fullMean _ _ _ _ _ _ _) (by positivity)) le_rfl

variable {B : Base d} {e : ℝ} {r s : Fin 5}

theorem flatPanel (q : Fare.RateAt D X L 2 4)
    (dx : disp (B.H r) D ≤ μ) (dy : disp (B.H s) D ≤ μ)
    (ox : WeightedNear D o (B.H r^19) 1) (oy : WeightedNear D o (B.H s^19) 1)
    (f : WeightedNear D e (ck (B.H r) (B.H s)) 1) :
    planar B r s X ≤ 4*flatMean e μ o+8*L := by
  rw [planar,evalGrid]
  apply avg_le
  intro i
  have t (j : F) : avg (fun k => avg (fun n => edge (flatPrefix (B.H r)) (B.H r) (B.H s) i j k n X)) ≤
      4*flatValue e μ o j+8*L := by
    apply avg_le
    intro k
    have m (n : F) : edge (flatPrefix (B.H r)) (B.H r) (B.H s) i j k n X ≤
        4*(flatStep e μ j*arc n+flatBase μ o)^2+8*L := by
      obtain ⟨g₁,g₂⟩ := flatBoth dx dy ox oy f n i j
      rw [edge,LinearMap.add_apply]
      exact (add_le_add (q g₁) (q g₂)).trans_eq (by ring)
    apply (avg_mono m).trans_eq
    rw [avg_add,avg_mul,avg_const,Oriented.arcSq]
    unfold flatValue
    ring
  apply (avg_mono t).trans_eq
  rw [avg_add,avg_mul,avg_const,flatExact]

#print axioms panelRate
#print axioms flatPanel
end
end MIPStar.Connes.Phase3Obstruction.Arc
