module

public import Connes.CommonCut.First

@[expose] public section
/-! Retain the combined leakage constraint at the first cut.
Its two summands need only be paid for once. -/
namespace MIPStar.Connes.JointTest

open ThomGame.Analysis
open Wide (outside)
open CommonCut (First Route Schedule w bill due due_pos)
open Refine (Channel)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {γ β ν η ρ : ℝ}
variable {sch : Schedule γ β ν η ρ} {a : Route sch U n} {c : Channel U β}

theorem leak (b : First a c) (i : Fin n) {Y : CMatrix d} (hy : 0 ≤ Y) (hle : Y ≤ b.Q i) :
    2^32*(normalizedTrace (a.B*c.symm Y)).re +
      16*(normalizedTrace (outside (Cover.state 0 a.F i)*c.symm Y)).re ≤
      3/32 * (normalizedTrace Y).re := by
  have ht := normalizedTrace_mul_re_mono (c.symm_pos hy) (a.leakage i)
  rw [normalizedTrace_mul_comm (c.symm Y),mul_smul_comm,normalizedTrace_real_smul,
    mul_add,normalizedTrace_add,Complex.add_re,mul_smul_comm,mul_one,
    normalizedTrace_real_smul,c.symm_trace,normalizedTrace_mul_comm (c.symm Y)] at ht
  have hp := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _
      (sub_nonneg.mpr (a.S_proj i).le_one) (c.symm_pos hy))).1
  rw [b.eq] at hle
  have hh := Coinage.penalty (due_pos a c i) le_rfl hy hle
  rw [due,bill,show 1-c.symm (a.S i) = c.symm (1-a.S i) by rw [map_sub,c.symm_one],
    mul_add,normalizedTrace_add,Complex.add_re,mul_smul_comm,
    normalizedTrace_real_smul,c.symm_flip Y,c.symm_flip Y] at hh
  unfold w at hh
  linarith only [ht,hp,hh]

end MIPStar.Connes.JointTest
