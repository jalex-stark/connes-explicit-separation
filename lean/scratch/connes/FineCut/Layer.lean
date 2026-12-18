module

public import scratch.connes.FineCut.Coverage
public import scratch.connes.FineCut.Obstruction
public import scratch.connes.Refine.Cost

/-!
# Uniform control of all compressed test images

Select a valid index for each half-rank test. To bound their total
energy it suffices to count every index, including unused indices.
The cost of the extra sum is one factor of 1/rad in the channel
tolerance for this last application of Refine.Layer.
-/

@[expose] public section
namespace MIPStar.Connes.FineCut

open AltPort Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

set_option exponentiation.threshold 2048

variable {d h n : ℕ} {U : Fin h → UnitaryMatrix d} {a : History U n}
variable {c : Channel U beta} {b : First a c}

noncomputable def relaxed (c : Channel U beta) : Channel U (rad⁻¹*beta) := by
  have h : beta ≤ rad⁻¹*beta := by norm_num [rad,beta]
  exact { c with defect := ⟨c.defect.beta_nonneg.trans h,
        fun X hx => (c.defect.distance X hx).trans (add_le_add le_rfl h),
        fun X hx => (c.defect.energy X hx).trans h⟩ }

namespace First

variable (b : First a c)
variable {ι : Type} [Fintype ι]

theorem inside_sum (P : ι → CMatrix d) (hs : (∑ j, P j) ≤ rad⁻¹ • (1 : CMatrix d)) :
    (∑ k : ι × Fin n, b.inside k.2 (P k.1)) ≤ (rad⁻¹*rad⁻¹) • (1 : CMatrix d) := by
  have hh := c.symm_mono hs
  rw [← Complex.coe_smul rad⁻¹,map_smul,Complex.coe_smul,c.symm_one] at hh
  have hi (i : Fin n) : (∑ j, b.inside i (P j)) ≤ rad⁻¹ • b.R i := by
    have ht := star_left_conjugate_le_conjugate hh (b.R i)
    rw [(b.proj i).isSelfAdjoint.star_eq,mul_smul_comm,smul_mul_assoc,mul_one,
      (b.proj i).isIdempotentElem.eq,map_sum,Finset.mul_sum,Finset.sum_mul] at ht
    exact ht
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => hi i).trans ?_
  rw [← Finset.smul_sum,mul_smul]
  exact smul_le_smul_of_nonneg_left b.sum_le (inv_nonneg.mpr rad_pos.le)

theorem total_energy [NeZero d] [DecidableEq ι] (P : ι → CMatrix d) (hp : ∀ i, 0 ≤ P i)
    (hs : (∑ j, P j) ≤ rad⁻¹ • (1 : CMatrix d)) :
    (∑ j, ∑ i, matrixCoordinateEnergy U (b.trial i (P j))) ≤ (rad⁻¹*(rad⁻¹*beta))^2 := by
  have hr := inv_pos.mpr rad_pos
  have hh := c.energy_bound (fun k : ι × Fin n => b.inside k.2 (P k.1))
    (fun k => b.inside_pos k.2 (hp k.1)) (mul_pos hr hr) (b.inside_sum P hs)
  rw [Fintype.sum_prod_type,mul_assoc] at hh
  exact hh

end First

namespace Second

variable (e : Second b)

def admissible (p : CMatrix d) (i : Fin n) : Prop := p ≤ e.Q i ∧ 2*p.rank ≤ (e.Q i).rank

noncomputable def selected (p : CMatrix d) : CMatrix d := by
  classical
  exact if h : ∃ i, e.admissible p i then b.trial h.choose p else 0

theorem selected_bound (p : CMatrix d) :
    matrixCoordinateEnergy U (e.selected p) ≤ ∑ i, matrixCoordinateEnergy U (b.trial i p) := by
  classical
  rw [selected]
  split_ifs with hh
  · exact Finset.single_le_sum (f := fun i => matrixCoordinateEnergy U (b.trial i p))
      (fun _ _ => matrixCoordinateEnergy_nonneg _ _) (Finset.mem_univ hh.choose)
  · rw [show matrixCoordinateEnergy U 0 = 0 by simp [matrixCoordinateEnergy]]
    exact Finset.sum_nonneg fun _ _ => matrixCoordinateEnergy_nonneg _ _

variable [NeZero d] [NeZero h]

theorem selected_test (i : Fin n) (p : CMatrix d) (hp : IsStarProjection p) (hn : p ≠ 0)
    (hle : p ≤ e.Q i) (hr : 2*p.rank ≤ (e.Q i).rank) :
    (normalizedTrace p).re / 32 ≤ (relaxed c).variance p +
      2^84 * matrixCoordinateEnergy U (e.selected p) := by
  classical
  have hh : ∃ i, e.admissible p i := ⟨i,hle,hr⟩
  rw [selected,dif_pos hh]
  exact e.test _ hp hn hh.choose_spec.1 hh.choose_spec.2

include e in
theorem to_layer : Nonempty (Layer (relaxed c) n) := by
  refine ⟨e.Q,e.proj,e.total,e.energy,e.bounded,e.coverage,e.selected,?_,e.selected_test⟩
  intro ι _ _ P hp hs
  exact (Finset.sum_le_sum fun j _ => e.selected_bound (P j)).trans (b.total_energy P hp hs)

end Second

theorem cover_of_history [NeZero d] [NeZero h] (a : History U n) (c : Channel U beta) :
    Nonempty (OverlapCover U n) := by
  obtain ⟨r⟩ := first a c
  obtain ⟨q⟩ := second r
  obtain ⟨t⟩ := q.to_layer
  obtain ⟨s⟩ := t.pick
  exact s.cover (by norm_num [rad,beta])

end MIPStar.Connes.FineCut
