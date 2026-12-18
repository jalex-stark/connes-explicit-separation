module

public import Connes.Pulse.Distance
public import Connes.FineCut.Envelope

/-! Six upper-half corrections use a factor two on the operator
envelope. The fifth envelope bounds all inputs and has total
overlap at most 63. This adapts FineCut.Envelope. -/

@[expose] public section
namespace MIPStar.Connes.Layered

open ThomGame.Analysis Refine
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra

variable {d h : ℕ} {U : Fin h → UnitaryMatrix d} {v : ℝ}
variable {ι : Type*} [Fintype ι] {p q : CMatrix d}

noncomputable def factor : ℕ → ℝ
  | 0 => 1
  | j+1 => 1 + 2 * factor j

noncomputable def envelope (c : Channel U v) (p : CMatrix d) : ℕ → CMatrix d
  | 0 => p
  | j+1 => p + (2:ℝ) • c.F (envelope c p j)

variable (c : Channel U v)

theorem envelope_mono (hp : 0 ≤ p) : Monotone (envelope c p) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero =>
    rw [envelope, envelope]
    exact le_add_of_nonneg_right (smul_nonneg (by norm_num) (c.pos _ hp))
  | succ j ih =>
    change p + (2:ℝ) • c.F (envelope c p j) ≤ p + (2:ℝ) • c.F (envelope c p (j+1))
    exact add_le_add le_rfl (smul_le_smul_of_nonneg_left (FineCut.mono c ih) (by norm_num))

theorem envelope_step (hp : 0 ≤ p) (hq : 0 ≤ q) {j : ℕ} (hqj : q ≤ envelope c p j)
    {s : ℝ} (hs : (1:ℝ)/2 ≤ s) :
    matrixSpectralCut (c.F q) s ≤ envelope c p (j+1) := by
  have ht := matrixSpectralCut_le_scaled (c.pos _ hq) (lt_of_lt_of_le (by norm_num) hs)
  have hr : s⁻¹ ≤ 2 := by
    have hh := one_div_le_one_div_of_le (by norm_num) hs
    norm_num [one_div] at hh
    exact hh
  rw [envelope]
  exact ht.trans ((smul_le_smul_of_nonneg_right hr (c.pos _ hq)).trans
    ((smul_le_smul_of_nonneg_left (FineCut.mono c hqj) (by norm_num)).trans
      (le_add_of_nonneg_left hp)))

theorem sum_envelope (P : ι → CMatrix d) (hs : (∑ i, P i) ≤ 1) (j : ℕ) :
    (∑ i, envelope c (P i) j) ≤ factor j • (1 : CMatrix d) := by
  induction j with
  | zero => simpa only [envelope, factor, one_smul] using hs
  | succ j ih =>
    simp only [envelope, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum]
    have hm := FineCut.mono c ih
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul, c.unital] at hm
    rw [factor, add_smul, one_smul, mul_smul]
    exact add_le_add hs (smul_le_smul_of_nonneg_left hm (by norm_num))

end MIPStar.Connes.Layered
