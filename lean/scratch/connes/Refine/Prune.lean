module

public import scratch.connes.Refine.Layer
public import scratch.connes.AltPort.MatrixProjectionExclusion
public import scratch.connes.AltPort.MatrixALTCorrectionTransfer

/-!
# Exclude all failing half-rank tests

Maximality is local to each rounded projection. The estimate of the
total discarded mass uses one sign family indexed by the dependent
sum of the local families. Projections at different indices need not
be orthogonal to one another.
-/

@[expose] public section
namespace MIPStar.Connes.Refine

open AltPort
open scoped CPCompat BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ} {c : Channel U v}

namespace Layer

variable (b : Layer c n)

def bad (i : Fin n) (p : CMatrix d) : Prop :=
  IsStarProjection p ∧ p ≠ 0 ∧ p ≤ b.Q i ∧ 2 * p.rank ≤ (b.Q i).rank ∧
    matrixCoordinateEnergy U p < (1/2:ℝ)^30 * (normalizedTrace p).re

structure Discard where
  s : Fin n → Finset (CMatrix d)
  fail : ∀ i, ∀ p ∈ s i, b.bad i p
  orth : ∀ i, (s i : Set (CMatrix d)).Pairwise (fun p q => p * q = 0)
  maximal : ∀ i q, b.bad i q → ¬(∀ p ∈ s i, p * q = 0)

theorem pick [NeZero d] : Nonempty b.Discard := by
  classical
  choose s hf ho hm using fun i => exists_matrixMaximalOrthogonalFamily (b.bad i)
    (fun _ hp => ⟨hp.1,hp.2.1⟩)
  exact ⟨s,hf,ho,hm⟩

end Layer

namespace Layer.Discard

variable {b : Layer c n} (a : b.Discard)

noncomputable abbrev L (i : Fin n) : CMatrix d := ∑ p : a.s i, p.val
noncomputable abbrev P (i : Fin n) := b.Q i - a.L i

theorem local_proj (i : Fin n) (p : a.s i) : IsStarProjection p.val :=
  (a.fail _ _ p.prop).1

theorem local_orth (i : Fin n) : Pairwise (fun p q : a.s i => p.val * q.val = 0) :=
  fun _ _ h => a.orth i (Subtype.property _) (Subtype.property _) (fun he => h (Subtype.ext he))

theorem L_proj (i : Fin n) : IsStarProjection (a.L i) :=
  matrixOrthogonalSum_projection _ (a.local_proj i) (a.local_orth i)

theorem L_le (i : Fin n) : a.L i ≤ b.Q i := by
  apply (projection_le_iff_mul_eq_left (a.L_proj i) (b.proj i)).mpr
  unfold L
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ =>
    (projection_le_iff_mul_eq_left (a.local_proj i p) (b.proj i)).mp (a.fail i _ p.prop).2.2.1

theorem proj (i : Fin n) : IsStarProjection (a.P i) :=
  (a.L_proj i).sub_of_mul_eq_left (b.proj i)
    ((projection_le_iff_mul_eq_left (a.L_proj i) (b.proj i)).mp (a.L_le i))

theorem le (i : Fin n) : a.P i ≤ b.Q i := sub_le_self _ (a.L_proj i).nonneg

theorem expansion (i : Fin n) (p : CMatrix d) (hp : IsStarProjection p)
    (hle : p ≤ a.P i) (hr : 2 * p.rank ≤ (a.P i).rank) :
    (1/2:ℝ)^30 * (normalizedTrace p).re ≤ matrixCoordinateEnergy U p := by
  by_contra! he
  have hn : p ≠ 0 := by
    intro h
    subst p
    have hh := matrixCoordinateEnergy_nonneg U (0 : CMatrix d)
    simpa using lt_of_le_of_lt hh he
  have hr' := hr.trans (matrixSubprojection_rank_le (a.proj i) (b.proj i) (a.le i))
  have ho := matrixOrthogonalSum_complement_orthogonal _ (a.local_proj i) (a.local_orth i)
    hp (hle.trans (sub_le_sub (b.proj i).le_one le_rfl))
  exact a.maximal i p ⟨hp,hn,hle.trans (a.le i),hr',he⟩ (fun q hq => ho ⟨q,hq⟩)

abbrev Index := Σ i, ↥(a.s i)
noncomputable abbrev tests (j : a.Index) : CMatrix d := j.2.val

theorem sum_tests : (∑ j : a.Index, a.tests j) = ∑ i, a.L i := by
  rw [Fintype.sum_sigma]

theorem total_bound : (∑ j : a.Index, a.tests j) ≤ rad⁻¹ • (1 : CMatrix d) := by
  rw [a.sum_tests]
  exact (Finset.sum_le_sum fun i _ => a.L_le i).trans b.bounded

theorem loss_eq :
    (∑ i, (normalizedTrace (b.Q i - a.P i)).re) =
    ∑ j : a.Index, (normalizedTrace (a.tests j)).re := by
  simp only [P, sub_sub_cancel]
  rw [← Complex.re_sum, ← normalizedTrace_sum, ← a.sum_tests, normalizedTrace_sum, Complex.re_sum]

end Layer.Discard

end MIPStar.Connes.Refine
