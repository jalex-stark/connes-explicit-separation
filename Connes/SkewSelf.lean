module

public import Connes.SkewMeasure

@[expose] public section
/-! SKEW §4. For the diagonal terms the chart is one-dimensional
and the order relation controls every translation. -/
namespace MIPStar.Connes.Skew
open Crown Grid ThomGame.Analysis ConnesSeven
variable {d : ℕ} {x : UnitaryMatrix d} {X : CMatrix d} {δ : ℝ}
    (h : Near δ (x^19) 1)
include h

theorem same (n i j k : F) :
    Near δ (section19 x x i j k*x^n.val) (section19 x x (i+n) j (k-n*j)) ∧
    Near δ (section19 x x i j k*x^n.val) (section19 x x i (j+n) k) := by
  have g : ck x x = 1 := by unfold ck; group
  simp only [section19,g,one_pow,mul_one]
  constructor
  · rw [mul_assoc,← pow_add x j.val n.val,add_comm j.val n.val,pow_add,
      ← mul_assoc]
    exact (h.add_exponents i n).right _
  · rw [mul_assoc]
    exact (h.add_exponents j n).left _

theorem same_shift (hx : matrixOpNorm X ≤ 1) : FiveSharp.Shift (2*δ) x x X where
  powers n i j k := ⟨(same h n i j k).1.action hx,(same h n i j k).2.action hx⟩
  inverse_powers n i j k := by
    have l := (same h n (i-n) j (k+n*j)).1.symm.right (x^n.val)⁻¹
    have r := (same h n i (j-n) k).2.symm.right (x^n.val)⁻¹
    rw [sub_add_cancel, add_sub_cancel_right, mul_inv_cancel_right] at l
    rw [sub_add_cancel, mul_inv_cancel_right] at r
    exact ⟨l.action hx,r.action hx⟩

theorem diagonal (hx : matrixOpNorm X ≤ 1) :
    (metric d).dot (loss x X) (loss x X) ≤
      (4097/4096)^2 * (metric d).dot X (loss x X) + 50000*δ^2 := by
  apply (FiveSharp.diagonal_bound (same_shift h hx)).trans
  unfold FiveSharp.factor
  linarith only [sq_nonneg δ]

#print axioms diagonal
end MIPStar.Connes.Skew
