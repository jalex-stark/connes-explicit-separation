module

public import Connes.SingleVar.Corner

@[expose] public section
/-!
Apply the single-variance argument on an arbitrary subpartition.
The two idempotence terms are charged on the inputs and their trace
adjoints. Scaling profiles as in Refine.Variance requires no estimate
on the number of blocks.
-/
namespace MIPStar.Connes.SingleVar
open ThomGame.Analysis
open Refine (Channel)
open FreshGap (middle first_pair)
open Ramp (twice)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {β : ℝ}
variable [NeZero d] (c : Channel U β)

theorem unit_norm (X : Fin n → CMatrix d) (hp : ∀ i, 0 ≤ X i)
    (hu : (∑ i, X i) ≤ 1) : Real.sqrt (∑ i, hsNorm (X i)^2) ≤ 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨zero_le_one, ?_⟩
  have ht := normalizedTrace_re_mono hu
  rw [normalizedTrace_one, Complex.one_re, normalizedTrace_sum, Complex.re_sum] at ht
  rw [one_pow]
  refine le_trans (Finset.sum_le_sum ?_) ht
  intro i _
  have hx := (Finset.single_le_sum (f := X) (fun i _ => hp i) (Finset.mem_univ i)).trans hu
  have hi := normalizedTrace_mul_re_mono (hp i) hx
  rwa [mul_one, Gauge.square (hp i).isSelfAdjoint] at hi

theorem sum_bound (X P : Fin n → CMatrix d)
    (hp : ∀ i, IsStarProjection (P i)) (hx : ∀ i, 0 ≤ X i) (he : ∀ i, P i * X i = X i)
    (hu : (∑ i, X i) ≤ 1) :
    (∑ i, (normalizedTrace (X i*X i * twice c (1-P i))).re) ≤
      (65/64 * 1024^2 * (∑ i, matrixCoordinateEnergy U (X i)) + 65*β^2) + 4100*β := by
  have h (i : Fin n) : (normalizedTrace (X i*X i * twice c (1-P i))).re ≤
      hsNorm (X i - c.F (X i))^2 +
        2*(hsNorm (X i) * hsNorm (c.F (X i) - c.F (c.F (X i)))) +
        2*(hsNorm (X i) * middle c (X i)) := by
    have hh := first_pair c (hx i)
    rw [normalizedTrace_mul_comm (twice c (X i))] at hh
    have hv := c.variance_le (hx i)
    rw [Channel.variance] at hv
    linarith only [corner c (hp i) (hx i).isSelfAdjoint (he i),hh,hv]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at h₁
  have hc (f : Fin n → ℝ) : (∑ i, hsNorm (X i) * f i) ≤ Real.sqrt (∑ i, f i ^2) :=
    (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) (unit_norm X hx hu))
  have h₂ := (hc _).trans (c.idempotence_sum X hx hu)
  have ht : (∑ i, c.T (X i)) ≤ 1 := by
    have hh := c.pos' _ (sub_nonneg.mpr hu)
    rwa [map_sub,c.unital',map_sum,sub_nonneg] at hh
  have h₃ : (∑ i, hsNorm (X i) * middle c (X i)) ≤ (1024+1)*β :=
    (hc _).trans (c.idempotence_sum _ (fun i => c.pos' _ (hx i)) ht)
  have hd := (SmoothCover.smooth_effects U c.F c.defect X hx hu).2
  rw [Refine.gap_inverse] at hd
  have h₄ := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    (fun i _ => matrixCoordinateEnergy_nonneg U (X i)))
  linarith only [h₁,h₂,h₃,(Real.sqrt_le_iff.mp hd).2,h₄,
    sq_nonneg (1024 * Real.sqrt (∑ i, matrixCoordinateEnergy U (X i)) - 64*β)]

end
end MIPStar.Connes.SingleVar
