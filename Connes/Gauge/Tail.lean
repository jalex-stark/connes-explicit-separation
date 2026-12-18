module

public import Connes.Gauge.Fourth
public import Connes.Moment.Clip
public import Connes.GyzInterface

/-! A trace estimate on the tails of small random sign sums. -/

@[expose] public section
namespace MIPStar.Connes.Gauge

open ThomGame.Analysis
open Moment (tail)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {ι : Type*} [Fintype ι] {d : ℕ} {X : ι → CMatrix d}

theorem square {Y : CMatrix d} (hy : IsSelfAdjoint Y) :
    (normalizedTrace (Y*Y)).re = hsNorm Y^2 := by
  have he := congrArg Complex.re (normalizedTrace_gram Y)
  rwa [hy.star_eq,Complex.ofReal_re] at he

theorem tail_point (r : ℝ) {Y : CMatrix d} (hy : IsSelfAdjoint Y) :
    hsNorm (tail (r • Y))^2 ≤
      (r^4/16)*(normalizedTrace ((Y*Y)*(Y*Y))).re := by
  have hs : IsSelfAdjoint (r • Y) := by
    change star (r • Y) = _
    rw [star_smul,star_trivial,hy.star_eq]
  have ht : IsSelfAdjoint (tail (r • Y)) := hs.sub IsSelfAdjoint.cfc
  have hh := normalizedTrace_re_mono (Moment.tail_square hs)
  rw [square ht,normalizedTrace_real_smul] at hh
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,normalizedTrace_real_smul] at hh
  exact hh.trans_eq (by ring)

theorem tail_sum [DecidableEq ι] (hx : ∀ i, IsSelfAdjoint (X i))
    (hu : (∑ i, X i * X i) ≤ 1) (r : ℝ) :
    (∑ ε : ι → Bool, hsNorm (tail (r • finiteSignSum X ε))^2) ≤
      (Fintype.card (ι → Bool) : ℝ) * (3*r^4/16) * ∑ i, hsNorm (X i)^2 := by
  have hn : 0 ≤ (Fintype.card (ι → Bool) : ℝ) := Nat.cast_nonneg _
  have ht := normalizedTrace_re_mono (smul_le_smul_of_nonneg_left (fourth hx hu) hn)
  rw [Nat.cast_smul_eq_nsmul,Fintype.card_smul_expect,normalizedTrace_sum,
    Complex.re_sum,normalizedTrace_real_smul,normalizedTrace_real_smul,
    normalizedTrace_sum,Complex.re_sum] at ht
  simp only [square (hx _)] at ht
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun ε _ => tail_point r (Moment.self_adjoint hx ε))).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ r^4/16)).trans_eq (by ring)

end MIPStar.Connes.Gauge
