module

public import Connes.Moment.Channel
public import Connes.Layered.Envelope
public import Connes.GyzInterface

/-!
# Separate tolerances for movement and image energy

Charge a starting projection if *any* projection below its fifth
upper bound has excessive image energy or distance. Witnesses for
different starting projections may overlap. The operator sum bound
for the upper bounds gives the required simultaneous control.
-/

@[expose] public section
namespace MIPStar.Connes.Layered

open ThomGame.Analysis Refine
open Pulse (Profile)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {γ ε v η u : ℝ}

noncomputable def costD (c : Channel U v) (q : CMatrix d) :=
  hsNorm (c.F q - q)^2 - 9/8*256^2 * matrixCoordinateEnergy U q
noncomputable def costE (c : Channel U v) (q : CMatrix d) :=
  matrixCoordinateEnergy U (c.F q)

def fails (δ : ℝ) (c : Channel U v) (f : CMatrix d → ℝ) (p : CMatrix d) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ ∃ q, IsStarProjection q ∧ q ≤ envelope c p 5 ∧
    δ * (normalizedTrace p).re < f q

structure Uniform (η : ℝ) (c : Channel U v) (p : CMatrix d) : Prop where
  close : ∀ q, IsStarProjection q → q ≤ envelope c p 5 →
    hsNorm (c.F q - q)^2 ≤ 9/8*256^2 * matrixCoordinateEnergy U q + 16*(η * (normalizedTrace p).re)
  small : ∀ q, IsStarProjection q → q ≤ envelope c p 5 →
    matrixCoordinateEnergy U (c.F q) ≤ (1/2)^22 * (η * (normalizedTrace p).re)

theorem sum_five {ι : Type*} [Fintype ι] (c : Channel U v) (P Q : ι → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise (fun i j => P i * P j = 0))
    (hq : ∀ i, Q i ≤ envelope c (P i) 5) : (∑ i, Q i) ≤ (63:ℝ) • (1 : CMatrix d) := by
  have he := sum_envelope c P (matrixOrthogonalSum_projection P hP horth).le_one 5
  rw [show factor 5 = 63 by norm_num [factor]] at he
  exact (Finset.sum_le_sum fun i _ => hq i).trans he

private theorem excess_bound (hu : 0 < u) (c : Channel U v) (f : CMatrix d → ℝ) (B : ℝ)
    (hc : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → CMatrix d), (∀ i, IsStarProjection (Q i)) →
      (∑ i, Q i) ≤ (63:ℝ) • (1 : CMatrix d) → (∑ i, f (Q i)) ≤ B)
    (s : Finset (CMatrix d)) (hs : ∀ p ∈ s, fails u c f p)
    (ho : (s : Set (CMatrix d)).Pairwise (fun p q => p*q = 0)) :
    (∑ p ∈ s, (normalizedTrace p).re) ≤ B / u := by
  classical
  choose Q hQ hle hcost using fun i : s => (hs i.val i.prop).2.2
  have hw : (∑ i : s, Q i) ≤ (63:ℝ) • (1 : CMatrix d) :=
    sum_five c Subtype.val Q (fun i => (hs i.val i.prop).1)
      (fun i j h => ho i.prop j.prop fun he => h (Subtype.ext he)) hle
  have ht := (Finset.sum_le_sum fun i _ => (hcost i).le).trans
    (hc Q hQ hw)
  rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun p : CMatrix d => (normalizedTrace p).re)] at ht
  exact (le_div_iff₀ hu).mpr (by rwa [mul_comm])

theorem exclude [NeZero d] [NeZero h] {c : Channel U v} (a : Profile c) (hp : 0 < η) :
    ∃ R : CMatrix d, IsStarProjection R ∧ (normalizedTrace (1-R)).re ≤ 2^30*v^2/η ∧
      ∀ p, IsStarProjection p → p ≠ 0 → p ≤ R → Uniform η c p := by
  have hD : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → CMatrix d), (∀ i, IsStarProjection (Q i)) →
      (∑ i, Q i) ≤ (63:ℝ) • (1 : CMatrix d) → (∑ i, costD c (Q i)) ≤ 9*(63*v)^2 := by
    intro ι _ _ Q hp hq
    have he := Pulse.scaled a Q (fun i => (hp i).nonneg) (by norm_num) hq
    unfold costD
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [he]
  have ht : 0 < (1/2)^22 * η := by positivity
  obtain ⟨R,hR,hb,_,he⟩ := exists_matrixProjection_excluding_two
    (fails (16*η) c (costD c)) (fails ((1/2)^22*η) c (costE c))
    (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => ⟨h.1,h.2.1⟩) _ _
    (excess_bound (show 0 < 16*η by positivity) c _ _ hD)
    (excess_bound ht c _ (63*(16/5*v^2)) fun Q hq hl => Moment.effects c Q
      (fun i => (hq i).nonneg) (fun i => (hq i).le_one) (by norm_num) hl)
  refine ⟨R,hR,hb.trans ?_,?_⟩
  · field_simp
    nlinarith only [sq_nonneg v]
  intro p h hn hle
  constructor
  · intro q hq hq'
    by_contra! hh
    exact (he p h hle).1 ⟨h,hn,q,hq,hq',by unfold costD; linarith only [hh]⟩
  · intro q hq hq'
    rw [← mul_assoc]
    exact le_of_not_gt fun hh => (he p h hle).2 ⟨h,hn,q,hq,hq',hh⟩

end MIPStar.Connes.Layered
