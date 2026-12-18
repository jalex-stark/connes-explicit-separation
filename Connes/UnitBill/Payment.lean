module

public import Connes.UnitBill.Double

@[expose] public section
/-! Test both penalties against the true subpartition of softly
truncated weights. The common penalty costs its trace only once. -/
namespace MIPStar.Connes.UnitBill
open ThomGame.Analysis
open Refine (Channel cap)
open Occupied (W W_pos W_le)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β s w v R : ℝ}
variable {B : CMatrix d} {D Q Z : Fin n → CMatrix d}

theorem pooled (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ B) (hr : (normalizedTrace B).re ≤ R) :
    ∑ i, (normalizedTrace (W (D i) s * B)).re ≤ R := by
  have h := normalizedTrace_mul_re_mono hb ((Finset.sum_le_sum
    (fun i _ => W_le (hd i) hs.le)).trans hu)
  rw [mul_one,normalizedTrace_mul_comm,Finset.sum_mul,normalizedTrace_sum,Complex.re_sum] at h
  exact h.trans hr

theorem payment (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ B) (hr : (normalizedTrace B).re ≤ R)
    (hq : ∀ i, w • (1-Q i) ≤ Z i+B)
    (hz : ∑ i, (normalizedTrace (W (D i) s * Z i)).re ≤ v) :
    w * ∑ i, (normalizedTrace (W (D i) s * (1-Q i))).re ≤ v+R := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => normalizedTrace_mul_re_mono (W_pos (D i) s) (hq i)
  simp only [mul_smul_comm,normalizedTrace_real_smul,←Finset.mul_sum,mul_add,normalizedTrace_add,
    Complex.add_re,Finset.sum_add_distrib] at h
  exact h.trans (add_le_add hz (pooled hd hu hs hb hr))

variable (c : Channel U β)

theorem single (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ B) (hr : (normalizedTrace B).re ≤ R)
    (hq : ∀ i, w • (1-Q i) ≤ c.symm (1-matrixSpectralCut (D i) (s^2))+B)
    (hv : ∑ i, c.variance (cap (CFC.sqrt (D i)) (s/2)) ≤ v) :
    w * ∑ i, (normalizedTrace (W (D i) s * (1-Q i))).re ≤ 2*v+R := by
  apply payment hd hu hs hb hr hq
  refine (Finset.sum_le_sum fun i _ => first_weighted c (hd i) hs).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

theorem twice (hd : ∀ i, 0 ≤ D i) (hu : ∑ i, D i ≤ 1) (hs : 0 < s)
    (hb : 0 ≤ B) (hr : (normalizedTrace B).re ≤ R)
    (hq : ∀ i, w • (1-Q i) ≤ c.symm (1-matrixSpectralCut (D i) (s^2))+B)
    (hv : ∑ i, c.variance (cap (CFC.sqrt (D i)) (s/2)) ≤ v) :
    w * ∑ i, (normalizedTrace (W (D i) s * (1-c.symm (Q i)))).re ≤ 4*v+R := by
  have he (i : Fin n) :
      w • (1-c.symm (Q i)) ≤ c.symm (c.symm (1-matrixSpectralCut (D i) (s^2)))+c.symm B := by
    have h := c.symm_mono (hq i)
    rwa [←Complex.coe_smul,map_smul,Complex.coe_smul,map_sub,c.symm_one,map_add] at h
  apply payment hd hu hs (c.symm_pos hb) ((congrArg Complex.re (c.symm_trace B)).le.trans hr) he
  refine (Finset.sum_le_sum fun i _ => second_weighted c (hd i) hs).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hv (by norm_num)

end
end MIPStar.Connes.UnitBill
