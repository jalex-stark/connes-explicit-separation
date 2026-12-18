module

public import Connes.ATCutMass.Step
public import Connes.ATCutCredit.Repair

@[expose] public section
/-! The five ATCutCredit corrections with a stronger movement field.
The marker and energy statements are unchanged. -/
namespace MIPStar.Connes.ATCutMass

open ThomGame.Analysis
open BroadClip (PairBound)
open Refine (Channel)
open ATCutCredit (layer rate cap Uniform exclude marker combined combined_pos combined_mass combined_test)
open Layered (dilute)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v η m t ρ : ℝ}

def Correct (U : Fin h → UnitaryMatrix d) (η : ℝ) (p q : CMatrix d) : Prop :=
  IsStarProjection q ∧ hsNorm (q-p)^2 ≤ 9/256*(normalizedTrace p).re ∧
    matrixCoordinateEnergy U q ≤ η*(normalizedTrace p).re

def Approved (U : Fin h → UnitaryMatrix d) (η ρ : ℝ) : Prop :=
  ∃ a : Permit.Allowance d ρ, 1-a.R ≤ a.B ∧
    ∀ p : CMatrix d, IsStarProjection p → p ≠ 0 → p ≤ a.R →
      a.credit p → matrixCoordinateEnergy U p ≤ (1/2)^27 * (normalizedTrace p).re →
      ∃ F, Correct U η p F

variable [NeZero d] [NeZero h] {c : Channel U v} {p : CMatrix d}

noncomputable def traveled : ℕ → ℝ
  | 0 => 0
  | j+1 => step j + traveled j

theorem trajectory (a : Pulse.Profile c) (k : PairBound c (2^26)) (hp : IsStarProjection p)
    (hm : m = (normalizedTrace p).re) (ht : t = η*m)
    (ht0 : 0 ≤ t) (ht1 : t ≤ (1/2)^70*m)
    (good : Uniform η c p)
    (he : matrixCoordinateEnergy (dilute U) p ≤ rate 0*t)
    (he' : matrixCoordinateEnergy (dilute U) p ≤ cap 0*m)
    (j : ℕ) (hj : j ≤ 5) :
    ∃ q, IsStarProjection q ∧ (j < 5 → q ≤ layer c j p) ∧
      matrixCoordinateEnergy (dilute U) q ≤ rate j*t ∧
      matrixCoordinateEnergy (dilute U) q ≤ cap j*m ∧
      hsNorm (q-p) ≤ traveled j * Real.sqrt m := by
  induction j with
  | zero =>
    refine ⟨p,hp,fun _ => le_rfl,he,he',?_⟩
    rw [sub_self,(hsNorm_eq_zero_iff _).mpr rfl,traveled,zero_mul]
  | succ j ih =>
    obtain ⟨q,hq,hl,hE,hE',hd⟩ := ih (by omega)
    obtain ⟨w,hw,hwl,hwE,hwE',hwd⟩ :=
      one a k hp hq hm ht hj ht0 ht1 good (hl hj) hE hE'
    refine ⟨w,hw,fun h => hwl (by omega),hwE,hwE',?_⟩
    have hh := (hsNorm_add_le (w-q) (q-p)).trans (add_le_add hwd hd)
    rwa [sub_add_sub_cancel,←add_mul,←traveled] at hh

theorem repair (a : Pulse.Profile c) (k : PairBound c (2^26)) (hp : IsStarProjection p)
    (hu : (1/2)^86 ≤ η) (hu' : η ≤ (1/2)^70) (good : Uniform η c p)
    (he : matrixCoordinateEnergy (dilute U) p ≤ (1/2)^27 * (normalizedTrace p).re) :
    ∃ w, Correct (dilute U) η p w := by
  have h0 := (Complex.nonneg_iff.mp (normalizedTrace_nonneg _ hp.nonneg)).1
  have hη : 0 < η := lt_of_lt_of_le (by norm_num) hu
  have hi : matrixCoordinateEnergy (dilute U) p ≤ rate 0*(η*(normalizedTrace p).re) := by
    rw [rate]
    linarith only [he,mul_le_mul_of_nonneg_right hu h0]
  obtain ⟨q,hq,-,hE,-,hd⟩ := trajectory a k hp rfl rfl (mul_nonneg hη.le h0)
    (mul_le_mul_of_nonneg_right hu' h0) good hi he 5 le_rfl
  rw [show rate 5 = 1 from rfl,one_mul] at hE
  have hh := pow_le_pow_left₀ (hsNorm_nonneg _) hd 2
  rw [mul_pow,Real.sq_sqrt h0] at hh
  exact ⟨q,hq,hh.trans (mul_le_mul_of_nonneg_right (by norm_num [traveled,step]) h0),hE⟩

theorem quality (f : Pulse.Profile c) (k : PairBound c (2^26)) (hv : 0 < v) (hu : (1/2)^86 ≤ η)
    (hu' : η ≤ (1/2)^70) :
    Approved (dilute U) η ((1/128)*v^2/η) := by
  have h : 0 < η := lt_of_lt_of_le (by norm_num) hu
  obtain ⟨R,hr,hb,hd⟩ := exclude f h
  obtain ⟨A,ha,ht,hE⟩ := marker c hv
  refine ⟨⟨R,combined η R A,fun p => (normalizedTrace (A*p)).re ≤
    (1/2:ℝ)^18 * (η * (normalizedTrace p).re),hr,combined_pos h hr ha,
    combined_mass h hr ha hb ht,fun _ => combined_test h hr ha⟩,?_,?_⟩
  · exact le_add_of_nonneg_right (smul_nonneg (by positivity : 0 ≤ 1/(8000*η))
      (FineCut.sandwich_pos hr ha))
  intro p hp hn hle hcost he
  exact repair f k hp hu hu' ⟨hd p hp hn hle,fun q hq hl => (hE p q hp hq hl).trans hcost⟩ he

end MIPStar.Connes.ATCutMass
