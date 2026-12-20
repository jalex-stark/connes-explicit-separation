import Connes.Phase3Obstruction.SundialSum

/-! Exact copies of the required sections from the regular six-tuple. The third commuting pair uses the stronger rotation law. -/
namespace MIPStar.Connes.Phase3Obstruction.Sundial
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

theorem models (u : Refined B δ) (i j : Fin 5) (hi : i.val ≤ 1) (hj : 2 ≤ j.val) :
    ChartModel (B.H i) (B.H j) δ 1 := by
  have g := u.regular
  have ac : Crown.Pair (3/8*δ) B.a B.c :=
    (show Crown.Pair (3/8*δ) B.c B.a from ⟨u.cc,u.ca⟩).symm
  have bc : Crown.Pair (3/8*δ) B.b B.c := ⟨u.bb,u.bc⟩
  have z {x y : UnitaryMatrix d} (a : Near δ (x^19) 1) (b : Near δ (y^19) 1)
      (p : Crown.Pair (3/8*δ) x y) : ChartModel x y δ 1 := by
    apply model (w:=1) a b p
    · rw [one_mul,ad,one_mul,inv_one,mul_one]
      exact (Near.refl _).mono a.pos
    · simp only [ad,one_mul,inv_one,mul_one]
  have z' {x : UnitaryMatrix d} (a : Near δ (x^19) 1) (p : Crown.Pair (3/8*δ) x B.c)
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

#print axioms models

end
end MIPStar.Connes.Phase3Obstruction.Sundial
