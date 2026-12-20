import Connes.Phase3Obstruction.EmberSum

/-! Exact copies of the required sections from the regular six-tuple. The third commuting pair uses the stronger rotation law. -/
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

open Ray (Regular)
variable {B : Six d}

theorem models (g : Regular B δ) (i j : Fin 5) (hi : i.val ≤ 1) (hj : 2 ≤ j.val) :
    ChartModel (B.H i) (B.H j) δ 1 := by
  have ac : Crown.Pair δ B.a B.c :=
    (show Crown.Pair δ B.c B.a from ⟨g.cc,g.ca⟩).symm
  have bc : Crown.Pair δ B.b B.c := ⟨g.bb,g.bc⟩
  have z {x y : UnitaryMatrix d} (a : Near δ (x^19) 1) (b : Near δ (y^19) 1)
      (p : Crown.Pair δ x y) : ChartModel x y δ 1 := by
    apply model (w:=1) a b p
    · rw [one_mul,ad,one_mul,inv_one,mul_one]
      exact (Near.refl _).mono a.pos
    · simp only [ad,one_mul,inv_one,mul_one]
  have z' {x : UnitaryMatrix d} (a : Near δ (x^19) 1) (p : Crown.Pair δ x B.c)
      (h : Near δ (ad B.r x) x) : ChartModel x B.d1 δ 1 ∧ ChartModel x B.e δ 1 := by
    refine ⟨model (w:=B.r) a g.oc p ?_ rfl,model (w:=B.r⁻¹) a g.oc p ?_ rfl⟩
    · rw [one_mul]
      exact h.symm
    · rw [one_mul]
      exact Near.ad_inv.mp h
  have a := z' g.oa ac (g.permutes 0)
  have b := z' g.ob bc (g.permutes 1)
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
    rcases (show j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl
  · exact z g.oa g.oc ac
  · exact a.1
  · exact a.2
  · exact z g.ob g.oc bc
  · exact b.1
  · exact b.2

theorem planar (g : Regular B δ) (i j : Fin 5) (hi : 2 ≤ i.val) (hj : i.val < j.val) :
    Near (3/2*δ) (ck (B.H i) (B.H j)) 1 := by
  have m : δ ≤ 3/2*δ := by linarith only [g.oa.pos]
  have e := g.cd.conjugate_one B.r⁻¹
  rw [Six.d1,ad_cancel'] at e
  rcases (show (i=2 ∧ j=3) ∨ (i=2 ∧ j=4) ∨ (i=3 ∧ j=4) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g.cd.mono m
  · exact e.swap.mono m
  · have u := (Near.refl B.d1).comm (ad_twice g.cycle B.c).symm
    exact (u.trans (g.cd.conjugate_one B.r)).mono (by linarith only [g.oa.pos])

#print axioms models
#print axioms planar

end
end MIPStar.Connes.Phase3Obstruction.Ember
