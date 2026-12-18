module

public import Connes.ATCutMass.Repair
public import Connes.ProbeWindow.Candidate

@[expose] public section
/-! Retain the stronger movement along the original ProbeWindow path. -/
namespace MIPStar.Connes.ATCutMass

open ThomGame.Analysis
open ProbeWindow (Candidate Minimal)
open Permit (Allowance)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {S p F : CMatrix d} {η ρ : ℝ} {k : Allowance d ρ}

structure Next (η : ℝ) (U : Fin h → UnitaryMatrix d) (k : Allowance d ρ) (S p F : CMatrix d) : Prop where
  eligible : Candidate U k S p
  minimal : Minimal U k S p
  corrected : Correct U η p F

theorem choose_next
    (good : ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ k.R → k.credit p →
      matrixCoordinateEnergy U p ≤ (1/2)^27 * (normalizedTrace p).re →
      ∃ F, Correct U η p F)
    (hex : ∃ p, Candidate U k S p) :
    ∃ p F, Next η U k S p F := by
  classical
  have hn : ∃ n : ℕ, ∃ p, Candidate U k S p ∧ p.rank = n := by
    obtain ⟨q,hq⟩ := hex
    exact ⟨_,q,hq,rfl⟩
  obtain ⟨p,hp,he⟩ := Nat.find_spec hn
  obtain ⟨F,hF⟩ := good p hp.proj hp.nonzero hp.allowed hp.credit hp.boundary.le
  refine ⟨p,F,hp,?_,hF⟩
  intro q hq
  rw [he]
  exact Nat.find_min' hn ⟨q,hq,rfl⟩

theorem Next.base (a : Next η U k S p F) : ProbeWindow.Next η U k S p F := by
  have h := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ a.eligible.proj.nonneg)).1
  exact ⟨a.eligible,a.minimal,a.corrected.1,
    a.corrected.2.1.trans (mul_le_mul_of_nonneg_right (by norm_num) h),a.corrected.2.2⟩

theorem Next.lower (a : Next η U k S p F) :
    247/256 * (normalizedTrace p).re ≤ (normalizedTrace F).re := by
  have h := abs_le.mp ((matrixProjection_trace_difference_le a.corrected.1
    a.eligible.proj).trans a.corrected.2.1)
  linarith only [h.1]

end MIPStar.Connes.ATCutMass
