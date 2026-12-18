module

public import Connes.TightCharge.Linear
public import Connes.TightCharge.Correction
public import Connes.Permit.Allowance

@[expose] public section
/-!
# A single test for both compression and local energy

Only excess movement has to be excluded from the domain R.
Charge the image energy test on R y R by its positive density.
The half cut is at most twice its input in operator order.
-/
namespace MIPStar.Connes.TightCharge

open ThomGame.Analysis Refine
open Layered (dilute)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v η ρ : ℝ}
variable {c : Channel U v} {R A y : CMatrix d}

noncomputable def combined (η : ℝ) (R A : CMatrix d) :=
  (1-R) + (1/(480*η)) • (R*A*R)

theorem combined_pos (h : 0 < η) (hr : IsStarProjection R) (ha : 0 ≤ A) :
    0 ≤ combined η R A :=
  add_nonneg hr.one_sub.nonneg (smul_nonneg (by positivity) (FineCut.sandwich_pos hr ha))

theorem combined_mass (h : 0 < η) (hr : IsStarProjection R) (ha : 0 ≤ A)
    (hb : (normalizedTrace (1-R)).re ≤ (1/32)*v^2/η)
    (ht : (normalizedTrace A).re ≤ 15 * (16/5*v^2)) :
    (normalizedTrace (combined η R A)).re ≤ (9/64)*v^2/η := by
  have hh := normalizedTrace_mul_re_mono ha hr.le_one
  rw [mul_one] at hh
  rw [combined,normalizedTrace_add,Complex.add_re,normalizedTrace_real_smul,
    normalizedTrace_mul_comm (R*A) R,←mul_assoc,hr.isIdempotentElem.eq,
    normalizedTrace_mul_comm R A]
  refine (add_le_add hb (mul_le_mul_of_nonneg_left (hh.trans ht) (by positivity))).trans ?_
  field_simp
  nlinarith only [sq_nonneg v]

theorem combined_test (h : 0 < η) (hr : IsStarProjection R) (ha : 0 ≤ A)
    (hy : IsStarProjection y)
    (hb : (normalizedTrace (combined η R A*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re) :
    (normalizedTrace ((1-R)*y)).re ≤ (1/2:ℝ)^32 * (normalizedTrace y).re ∧
      (normalizedTrace (A * matrixHalfProjection (R*y*R))).re ≤
        (1/2:ℝ)^22 * (η * (normalizedTrace (matrixHalfProjection (R*y*R))).re) := by
  rw [combined,add_mul,smul_mul_assoc,normalizedTrace_add,Complex.add_re,normalizedTrace_real_smul,
    mul_assoc R A R,mul_assoc R (A*R) y,normalizedTrace_mul_comm R,
    mul_assoc A R y,mul_assoc A (R*y) R] at hb
  have ht := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ hr.one_sub.nonneg hy.nonneg)).1
  have hz := FineCut.sandwich_pos hr hy.nonneg
  have hm := (Complex.nonneg_iff.mp (normalizedTrace_mul_nonneg _ _ ha hz)).1
  have hh := (le_add_of_nonneg_right (mul_nonneg (show 0 ≤ 1/(480*η) by positivity) hm)).trans hb
  refine ⟨hh,?_⟩
  have hl := (le_add_of_nonneg_left ht).trans hb
  rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 480*η)] at hl
  have hq := normalizedTrace_mul_re_mono ha (matrixSpectralCut_le_scaled hz
    (by norm_num : (0:ℝ) < 1/2))
  rw [mul_smul_comm,normalizedTrace_real_smul] at hq
  have hs : 15/16 * (normalizedTrace y).re ≤ (normalizedTrace (matrixHalfProjection (R*y*R))).re := by
    have hi : (normalizedTrace y).re - 2*(normalizedTrace ((1-R)*y)).re ≤
        (normalizedTrace (matrixHalfProjection (R*y*R))).re := by
      simp only [normalizedTrace_re]
      exact matrixHalfProjection_compression_trace_ge d hr hy
    linarith only [hh,hi,ht]
  change (normalizedTrace (A * matrixSpectralCut (R*y*R) (1/2))).re ≤ _
  linarith only [hq,hl,mul_le_mul_of_nonneg_left hs h.le]

open Permit (Quality)

theorem quality [NeZero d] [NeZero h] (f : Pulse.Profile c) (hv : 0 < v) (hu : (1/2)^90 ≤ η) :
    Quality (dilute U) η ((9/64)*v^2/η) := by
  have h : 0 < η := lt_of_lt_of_le (by norm_num) hu
  obtain ⟨R,hr,hb,hd⟩ := exclude f h
  obtain ⟨A,ha,ht,hE⟩ := marker c hv
  refine ⟨⟨R,combined η R A,fun p => (normalizedTrace (A*p)).re ≤
    (1/2:ℝ)^22 * (η * (normalizedTrace p).re),hr,combined_pos h hr ha,
    combined_mass h hr ha hb ht,fun _ => combined_test h hr ha⟩,?_⟩
  intro p hp hn hle hcost he
  exact repair_good f hp hu ⟨hd p hp hn hle,fun q hq hl => (hE p q hp hq hl).trans hcost⟩ he

end MIPStar.Connes.TightCharge
