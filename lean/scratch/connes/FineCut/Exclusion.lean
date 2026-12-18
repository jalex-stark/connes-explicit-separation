module

public import scratch.connes.FineCut.Envelope
public import scratch.connes.AltPort.MatrixProjectionExclusion

/-!
# Uniform exclusion for the entire correction chain

Charge a starting projection if *any* projection below its fourth
upper bound has excessive image energy or distance. Witnesses for
different starting projections may overlap. The operator sum bound
for the upper bounds gives the required simultaneous control.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open AltPort Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

noncomputable def sigma : ℝ := (1/2)^384

theorem sigma_pos : 0 < sigma := by norm_num [sigma]

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}

def excess (c : Channel U v) (f : CMatrix d → ℝ) (p : CMatrix d) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ ∃ q, IsStarProjection q ∧ q ≤ envelope c p 4 ∧
    sigma * (normalizedTrace p).re < f q

noncomputable def costD (c : Channel U v) (q : CMatrix d) :=
  hsNorm (c.F q - q)^2 - 2*1024^2 * matrixCoordinateEnergy U q

noncomputable def costE (c : Channel U v) (q : CMatrix d) :=
  matrixCoordinateEnergy U (c.F q)

structure Good (c : Channel U v) (p : CMatrix d) : Prop where
  close : ∀ q, IsStarProjection q → q ≤ envelope c p 4 →
    hsNorm (c.F q - q)^2 ≤ 2*1024^2 * matrixCoordinateEnergy U q + sigma * (normalizedTrace p).re
  small : ∀ q, IsStarProjection q → q ≤ envelope c p 4 →
    matrixCoordinateEnergy U (c.F q) ≤ sigma * (normalizedTrace p).re

variable [NeZero d]

omit [NeZero d] in
private theorem excess_bound (c : Channel U v) (f : CMatrix d → ℝ) (B : ℝ)
    (hc : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → CMatrix d), (∀ i, 0 ≤ Q i) →
      (∑ i, Q i) ≤ (121:ℝ) • (1 : CMatrix d) → (∑ i, f (Q i)) ≤ B)
    (s : Finset (CMatrix d)) (hs : ∀ p ∈ s, excess c f p)
    (ho : (s : Set (CMatrix d)).Pairwise (fun p q => p*q = 0)) :
    (∑ p ∈ s, (normalizedTrace p).re) ≤ B / sigma := by
  classical
  choose Q hQ hle hcost using fun i : s => (hs i.val i.prop).2.2
  have hw : (∑ i : s, Q i) ≤ (121:ℝ) • (1 : CMatrix d) :=
    sum_inputs c Subtype.val Q (fun i => (hs i.val i.prop).1)
      (fun i j h => ho i.prop j.prop fun he => h (Subtype.ext he)) hle
  have ht := (Finset.sum_le_sum fun i _ => (hcost i).le).trans
    (hc Q (fun i => (hQ i).nonneg) hw)
  rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun p : CMatrix d => (normalizedTrace p).re)] at ht
  exact (le_div_iff₀ sigma_pos).mpr (by rwa [mul_comm])

private theorem exceptional_budget (v : ℝ) (h0 : 0 ≤ v) (hv : v ≤ (1/2:ℝ)^372) :
    2*(121*v)^2 / sigma + (121*v)^2 / sigma ≤ accuracy := by
  have hs := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 121) h0)
    (mul_le_mul_of_nonneg_left hv (by norm_num)) 2
  exact (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
    sigma_pos.le) (div_le_div_of_nonneg_right hs sigma_pos.le)).trans
      (by norm_num [accuracy,sigma])

theorem exclude (c : Channel U v) (hv : v ≤ (1/2:ℝ)^372) :
    ∃ R : CMatrix d, IsStarProjection R ∧ (normalizedTrace (1-R)).re ≤ accuracy ∧
      ∀ p, IsStarProjection p → p ≠ 0 → p ≤ R → Good c p := by
  have hD : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → CMatrix d), (∀ i, 0 ≤ Q i) →
      (∑ i, Q i) ≤ (121:ℝ) • (1 : CMatrix d) → (∑ i, costD c (Q i)) ≤ 2*(121*v)^2 := by
    intro ι _ _ Q hp hq
    have he := (map_bounds c Q hp (by norm_num) hq).2
    unfold costD
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [he]
  obtain ⟨R,hR,ht,_,he⟩ := exists_matrixProjection_excluding_two
    (excess c (costD c)) (excess c (costE c))
    (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => ⟨h.1,h.2.1⟩) _ _
    (excess_bound c _ _ hD)
    (excess_bound c _ ((121*v)^2) fun Q hp hq => (map_bounds c Q hp (by norm_num) hq).1)
  refine ⟨R,hR,ht.trans (exceptional_budget _ c.defect.beta_nonneg hv),?_⟩
  intro p hp hn hle
  constructor
  · intro q hq h
    by_contra! hh
    exact (he p hp hle).1 ⟨hp,hn,q,hq,h,by unfold costD; linarith only [hh]⟩
  · intro q hq h
    exact le_of_not_gt fun hh => (he p hp hle).2 ⟨hp,hn,q,hq,h,hh⟩

end MIPStar.Connes.FineCut
