module

public import Connes.Lines.Test

@[expose] public section
/-! FINITE2.md §6. For a positive operator, taking repeated squares cannot
produce new eigendirections above zero. We apply this directly to matrices. -/
namespace MIPStar.Connes.Lines

open ThomGame.Analysis Crown
noncomputable section

variable {m h : ℕ} [NeZero m] (W : Fin h → UnitaryMatrix m)

theorem positive (k : ℕ) (X : CMatrix m) :
    0 ≤ (metric m).dot X (heat W (steps*k) X) := by
  let n := 2^110 * k
  have hn : steps*k = n + n := by
    rw [← two_mul,← mul_assoc]
    rfl
  rw [hn,heat,pow_add,Module.End.mul_apply]
  rw [← heat_adj W n]
  exact (metric m).pos _

theorem eigen_nonneg {k : ℕ} {X : CMatrix m} {a : ℝ} (hx : X ≠ 0)
    (ha : heat W (steps*k) X = a • X) : 0 ≤ a := by
  have hv := positive W k X
  rw [ha,Form.scale',metric_self] at hv
  exact nonneg_of_mul_nonneg_left hv
    (sq_pos_of_ne_zero ((hsNorm_eq_zero_iff X).not.mpr hx))

theorem root_step {k : ℕ} {X : CMatrix m} {a : ℝ} (ha : 0 < a)
    (hs : heat W (steps*(k*2)) X = a • X) :
    heat W (steps*k) X = Real.sqrt a • X := by
  have h' : heat W (steps*k) (heat W (steps*k) X) = a • X := by
    rw [← mul_assoc,mul_two,heat,pow_add,Module.End.mul_apply] at hs
    exact hs
  by_contra hn
  have hy : heat W (steps*k) (heat W (steps*k) X - Real.sqrt a • X) =
      (-Real.sqrt a) • (heat W (steps*k) X - Real.sqrt a • X) := by
    rw [map_sub,heat_real,h',neg_smul,smul_sub,smul_smul,
      ← sq,Real.sq_sqrt ha.le,neg_sub]
  exact (neg_lt_zero.mpr (Real.sqrt_pos.mpr ha)).not_ge
    (eigen_nonneg W (sub_ne_zero.mpr hn) hy)

/-- Recover a G-eigenvector from an eigenvector of a dyadic power. -/
theorem lift_eigen (n : ℕ) {X : CMatrix m} {a : ℝ} (ha : 0 < a)
    (hs : heat W (steps*2^n) X = a • X) :
    ∃ b : ℝ, 0 < b ∧ heat W steps X = b • X ∧ a = b^(2^n : ℕ) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero,mul_one] at hs
    exact ⟨a,ha,hs,by rw [pow_zero,pow_one]⟩
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨b,hb,he,hm⟩ := ih (Real.sqrt_pos.mpr ha) (root_step W ha hs)
    exact ⟨b,hb,he,by rw [pow_succ,pow_mul,← hm,Real.sq_sqrt ha.le]⟩

#print axioms lift_eigen

end
end MIPStar.Connes.Lines
