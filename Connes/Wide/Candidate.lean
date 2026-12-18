module

public import Connes.Permit.Allowance
public import Connes.GyzInterface

@[expose] public section
/-!
# Trace-tested candidates

Apply the Gao–Yu–Zhi low-cut estimate at κ = 32, before the
specialization to κ ≤ 1, and use a tighter bound on the movement.
The projection must lie in R, have small energy and have at most nine
128ths of its trace outside the low spectral space. We impose no
operator inclusion between that space and R.
-/

namespace MIPStar.Connes.Wide

open ThomGame.Analysis
open Survey (product_bound)
open Permit (Allowance)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {S p F : CMatrix d} {η ρ : ℝ} {k : Allowance d ρ}

noncomputable abbrev outside (S : CMatrix d) :=
  1 - matrixClosedLowSpectralCut S (1/16)

theorem outside_proj (S : CMatrix d) : IsStarProjection (outside S) :=
  (matrixClosedLowSpectralCut_isStarProjection _ _).one_sub

structure Candidate (U : Fin h → UnitaryMatrix d) (k : Allowance d ρ)
    (S p : CMatrix d) : Prop where
  proj : IsStarProjection p
  nonzero : p ≠ 0
  allowed : p ≤ k.R
  boundary : matrixCoordinateEnergy U p < 25/4 * (1/2:ℝ)^32 * (normalizedTrace p).re
  leak : (normalizedTrace (outside S * p)).re ≤ 9/128 * (normalizedTrace p).re
  credit : k.credit p

def Minimal (U : Fin h → UnitaryMatrix d) (k : Allowance d ρ) (S p : CMatrix d) : Prop :=
  ∀ q, Candidate U k S q → p.rank ≤ q.rank

structure Next (η : ℝ) (U : Fin h → UnitaryMatrix d) (k : Allowance d ρ) (S p F : CMatrix d) : Prop where
  eligible : Candidate U k S p
  minimal : Minimal U k S p
  corrected : MatrixProjectionImprovement U Cover.kappa η p F

theorem choose_next
    (good : ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ k.R → k.credit p →
      matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 →
      ∃ F, MatrixProjectionImprovement U Cover.kappa η p F)
    (hex : ∃ p, Candidate U k S p) :
    ∃ p F, Next η U k S p F := by
  classical
  have hn : ∃ n : ℕ, ∃ p, Candidate U k S p ∧ p.rank = n := by
    obtain ⟨q,hq⟩ := hex
    exact ⟨_,q,hq,rfl⟩
  obtain ⟨p,hp,he⟩ := Nat.find_spec hn
  have ht := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ hp.proj.nonneg)).1
  have h₁ : matrixCoordinateEnergy U p ≤ Cover.kappa * (normalizedTrace p).re / 64 := by
    unfold Cover.kappa
    linarith only [ht,hp.boundary]
  obtain ⟨F,hF⟩ := good p hp.proj hp.nonzero hp.allowed hp.credit h₁
  refine ⟨p,F,hp,?_,hF⟩
  intro q hq
  rw [he]
  exact Nat.find_min' hn ⟨q,hq,rfl⟩

namespace Next

variable (a : Next η U k S p F)
include a

theorem close : hsNorm (F-p)^2 ≤ 225/4096 * (normalizedTrace p).re := by
  have hd := a.corrected.2.1
  unfold Cover.kappa at hd
  linarith only [hd,a.eligible.boundary]

theorem mass : 119/128 * (normalizedTrace p).re ≤ (normalizedTrace F).re ∧
    (normalizedTrace F).re ≤ 137/128 * (normalizedTrace p).re := by
  have ht := abs_le.mp ((matrixProjection_trace_difference_le a.corrected.1 a.eligible.proj).trans a.close)
  have hp := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ a.eligible.proj.nonneg)).1
  constructor <;> linarith only [ht.1,ht.2,hp]

theorem increment (hs : 0 ≤ S) :
    3/8 * (normalizedTrace F).re ≤ matrixALTSelectionPotential (S+F) - matrixALTSelectionPotential S := by
  have h := product_bound (outside_proj S) a.eligible.proj a.corrected.1
  have ht := a.eligible.leak
  simp only [outside,sub_mul,one_mul,normalizedTrace_sub,Complex.sub_re] at h ht
  have hnonneg := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ a.eligible.proj.nonneg)).1
  have hm := abs_le.mp ((matrixProjection_trace_difference_le
    a.corrected.1 a.eligible.proj).trans a.close)
  have hh := matrixALTSelectionPotential_increment_ge_source hs a.corrected.1
    (by norm_num : (0:ℝ) ≤ 32)
  unfold matrixTraceReal at hh
  rw [show (32:ℝ)/512 = 1/16 by norm_num,← normalizedTrace_re] at hh
  linarith only [hh,hm.1,a.close,h,ht,hnonneg]

end Next
end MIPStar.Connes.Wide
