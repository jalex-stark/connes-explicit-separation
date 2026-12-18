module

public import Connes.Layered.Exclusion

@[expose] public section
/-!
# A hard domain restriction for movement alone

The factor 15 upper bound is the same for every witness.
The scaled estimate for displacements is applied only to
the witnesses to excess movement.
-/
namespace MIPStar.Connes.TightCharge
open Layered (costD envelope sum_envelope factor)
open ThomGame.Analysis Refine
open Pulse (Profile)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {γ ε v η u : ℝ}

def fails (δ : ℝ) (c : Channel U v) (f : CMatrix d → ℝ) (p : CMatrix d) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ ∃ q, IsStarProjection q ∧ q ≤ envelope c p 3 ∧
    δ * (normalizedTrace p).re < f q

theorem sum_three {ι : Type*} [Fintype ι] (c : Channel U v) (P Q : ι → CMatrix d)
    (hP : ∀ i, IsStarProjection (P i))
    (horth : Pairwise (fun i j => P i * P j = 0))
    (hq : ∀ i, Q i ≤ envelope c (P i) 3) : (∑ i, Q i) ≤ (15:ℝ) • (1 : CMatrix d) := by
  have he := sum_envelope c P (matrixOrthogonalSum_projection P hP horth).le_one 3
  rw [show factor 3 = 15 by norm_num [factor]] at he
  exact (Finset.sum_le_sum fun i _ => hq i).trans he

structure Uniform (η : ℝ) (c : Channel U v) (p : CMatrix d) : Prop where
  close : ∀ q, IsStarProjection q → q ≤ envelope c p 3 →
    hsNorm (c.F q - q)^2 ≤ 9/8*256^2 * matrixCoordinateEnergy U q + 2^16*(η * (normalizedTrace p).re)
  small : ∀ q, IsStarProjection q → q ≤ envelope c p 3 →
    matrixCoordinateEnergy U (c.F q) ≤ (1/2)^22 * (η * (normalizedTrace p).re)

private theorem excess_bound (hu : 0 < u) (c : Channel U v) (f : CMatrix d → ℝ) (B : ℝ)
    (hc : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → CMatrix d), (∀ i, IsStarProjection (Q i)) →
      (∑ i, Q i) ≤ (15:ℝ) • (1 : CMatrix d) → (∑ i, f (Q i)) ≤ B)
    (s : Finset (CMatrix d)) (hs : ∀ p ∈ s, fails u c f p)
    (ho : (s : Set (CMatrix d)).Pairwise (fun p q => p*q = 0)) :
    (∑ p ∈ s, (normalizedTrace p).re) ≤ B / u := by
  classical
  choose Q hQ hle hcost using fun i : s => (hs i.val i.prop).2.2
  have hw : (∑ i : s, Q i) ≤ (15:ℝ) • (1 : CMatrix d) :=
    sum_three c Subtype.val Q (fun i => (hs i.val i.prop).1)
      (fun i j h => ho i.prop j.prop fun he => h (Subtype.ext he)) hle
  have ht := (Finset.sum_le_sum fun i _ => (hcost i).le).trans
    (hc Q hQ hw)
  rw [← Finset.mul_sum, Finset.sum_coe_sort s (fun p : CMatrix d => (normalizedTrace p).re)] at ht
  exact (le_div_iff₀ hu).mpr (by rwa [mul_comm])

theorem exclude [NeZero d] {c : Channel U v} (a : Profile c) (hp : 0 < η) :
    ∃ R : CMatrix d, IsStarProjection R ∧ (normalizedTrace (1-R)).re ≤ (1/32)*v^2/η ∧
      ∀ p, IsStarProjection p → p ≠ 0 → p ≤ R →
        ∀ q, IsStarProjection q → q ≤ envelope c p 3 →
          hsNorm (c.F q-q)^2 ≤ 9/8*256^2 * matrixCoordinateEnergy U q +
            2^16*(η * (normalizedTrace p).re) := by
  have hD : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (Q : ι → CMatrix d), (∀ i, IsStarProjection (Q i)) →
      (∑ i, Q i) ≤ (15:ℝ) • (1 : CMatrix d) → (∑ i, costD c (Q i)) ≤ 9*(15*v)^2 := by
    intro ι _ _ Q hp hq
    have he := Pulse.scaled a Q (fun i => (hp i).nonneg) (by norm_num) hq
    unfold costD
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith only [he]
  obtain ⟨R,hR,hb,_,he⟩ := exists_matrixProjection_excluding_two
    (fails (2^16*η) c (costD c)) (fun _ => False)
    (fun _ h => ⟨h.1,h.2.1⟩) (fun _ h => h.elim) _ 0
    (excess_bound (show 0 < 2^16*η by positivity) c _ _ hD)
    (by
      intro s hs _
      rw [Finset.eq_empty_of_forall_notMem (fun i h => hs i h),Finset.sum_empty])
  refine ⟨R,hR,hb.trans ?_,?_⟩
  · field_simp
    nlinarith only [sq_nonneg v]
  intro p h hn hle q hq hq'
  by_contra! hh
  exact (he p h hle).1 ⟨h,hn,q,hq,hq',by unfold costD; linarith only [hh]⟩

end MIPStar.Connes.TightCharge
