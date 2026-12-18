module

public import Connes.CrownFive
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
/-! FINITE2 §2. Reindex all powers as a 95-entry tuple so the same heat
argument can be used here as for the six shears. -/

namespace MIPStar.Connes.Crown

open ThomGame.Analysis Grid Finset
noncomputable section
variable {d h : ℕ}

/-- GYZ lazy energy in displacement notation. -/
def cost (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :=
  lazyMarkovWeight h * ∑ i, disp (U i) X ^ 2

theorem cost_pos (U : Fin h → UnitaryMatrix d) (X : CMatrix d) : 0 ≤ cost U X :=
  mul_nonneg (lazyMarkovWeight_nonneg h) (sum_nonneg fun _ _ => sq_nonneg _)

theorem cost_dot [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    (metric d).dot X (X - matrixLazyMarkov U X) = cost U X := by
  rw [metric_complex, matrixLazyMarkov_energy]
  simp only [cost, disp_eq, matrixCoordinateEnergy]

theorem cost_sum [NeZero h] (U : Fin h → UnitaryMatrix d) (X : CMatrix d) :
    ∑ i, disp (U i) X ^ 2 = (4 * (h : ℝ)) * cost U X := by
  rw [cost, lazyMarkovWeight, ← mul_assoc, mul_inv_cancel₀, one_mul]
  exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (NeZero.ne h))

theorem cost_single [NeZero h] (U : Fin h → UnitaryMatrix d) (X : CMatrix d) (i : Fin h) :
    disp (U i) X ^ 2 ≤ (4 * (h : ℝ)) * cost U X := by
  rw [← cost_sum]
  exact single_le_sum (f := fun j => disp (U j) X ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)

theorem cost_sup [NeZero h] (U : Fin h → UnitaryMatrix d) (X : CMatrix d)
    {r : ℝ} (hU : ∀ i, disp (U i) X ≤ r) :
    Real.sqrt (cost U X) ≤ r/2 := by
  have h0 := NeZero.ne h
  have hr := (disp_pos _ _).trans (hU 0)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have v := sum_le_sum (s := univ)
    (fun i _ => pow_le_pow_left₀ (disp_pos _ _) (hU i) 2)
  rw [cost_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at v
  have k : 0 < (h : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  apply (mul_le_mul_iff_right₀ k).mp
  linarith only [v]

namespace Base

/-- The index 19i+j is the j-th power of the i-th positive generator. -/
def index : Fin 5 × F ≃ Fin 95 := finProdFinEquiv

def powers (B : Base d) (w : Fin 95) :=
  B.H (index.symm w).1 ^ (index.symm w).2.val

theorem sum_pow {E : Type*} [AddCommMonoid E] (B : Base d)
    (f : UnitaryMatrix d → E) :
    ∑ i, f (B.powers i) = ∑ i, ∑ n : F, f (B.H i ^ n.val) := by
  rw [← Equiv.sum_comp index (fun i => f (B.powers i)), Fintype.sum_prod_type]
  simp only [powers, Equiv.symm_apply_apply]

theorem markov_powers (B : Base d) (X : CMatrix d) :
    B.lap X = (10 : ℝ) • (X - matrixLazyMarkov B.powers X) := by
  have m := B.sum_pow (fun u => act u X + act u⁻¹ X)
  rw [matrixLazyMarkov_apply]
  unfold act at m
  rw [m, Complex.coe_smul, Complex.coe_smul, lazyMarkovWeight]
  simp only [lap, loss, cyclic, avg, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, Nat.cast_ofNat, sum_add_distrib, ← smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  norm_num
  module

variable {B : Base d} {δ : ℝ}

/-- The bounded quadratic gap for the expanded tuple. -/
theorem Inputs.power_gap [NeZero d] (h : B.Inputs δ) (hd : 81920*(512*δ) ≤ 1)
    (X : CMatrix d) (hx : matrixOpNorm X ≤ 1) :
    1/160 * cost B.powers X ≤ hsNorm (X - matrixLazyMarkov B.powers X)^2 + 2^27*δ := by
  have g := h.positive_gap hd X hx
  rw [markov_powers, (metric d).scale', hs_scale, cost_dot, abs_of_pos (by norm_num :
    (0 : ℝ) < 10)] at g
  linarith only [g,h.pos]

#print axioms markov_powers
#print axioms Inputs.power_gap

end Base

end
end MIPStar.Connes.Crown
