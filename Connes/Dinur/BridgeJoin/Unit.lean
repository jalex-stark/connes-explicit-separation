import Connes.Dinur.BridgeJoin.Move

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Normalisation for a single genuine projective strategy. The proof
uses an unnormalised comparison loss, so the zero-mass case needs no
division. -/

variable {X Y A B U V : Type} [Fintype A] [Fintype B]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
  {p : ℝ} {α : X → ℝ} {β : Y → ℝ} {m : X → Y → A → B → ℝ}
  (T : Transfer U V p α β m)

omit [DecidableEq U] [DecidableEq V] in
theorem pair_scale (v : U × V → ℂ) (M : Op U) (N : Op V) (r : ℝ) :
    pair (r • v) M N = r^2 * pair v M N := by
  simp only [pair, star_smul, star_trivial, smul_dotProduct, Matrix.mulVec_smul,
    dotProduct_smul, smul_smul]
  simp [Complex.real_smul, pow_two]

theorem complement (v : U × V → ℂ) (P : Projectors A U) (Q : Projectors B V)
    (test : A → B → Bool) : event v P Q (fun a b => !(test a b)) =
      sq v - event v P Q test := by
  rw [eq_sub_iff_add_eq, ← pair_one, ← P.sum, ← Q.sum, pair_sum_l]
  unfold event
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [pair_sum_r, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  cases h : test a b <;> simp [h]

theorem event_scale (v : U × V → ℂ) (P : Projectors A U) (Q : Projectors B V)
    (test : A → B → Bool) (r : ℝ) :
    event (r • v) P Q test = r^2 * event v P Q test := by
  simp only [event, pair_scale, Finset.mul_sum, mul_ite, mul_zero]

namespace Transfer

def unit : U × V → ℂ := (Real.sqrt p)⁻¹ • T.ξ

include T in
theorem nn : 0 ≤ p := by rw [← T.ref]; exact sq_nonnegative _

theorem unit_sq (hp : 0 < p) : sq T.unit = 1 := by
  rw [unit, ← pair_one, pair_scale, pair_one, T.ref, inv_pow, Real.sq_sqrt hp.le,
    inv_mul_cancel₀ hp.ne']

theorem unit_norm (hp : 0 < p) : star T.unit ⬝ᵥ T.unit = 1 := by
  rw [dot_sq,T.unit_sq hp,Complex.ofReal_one]

theorem unit_eval (hp : 0 < p) (x : X) (y : Y) (test : A → B → Bool) :
    event T.ξ (T.P x) (T.Q y) test = p * event T.unit (T.P x) (T.Q y) test := by
  rw [unit,event_scale,inv_pow,Real.sq_sqrt hp.le,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

end Transfer

/-- The inspected passing probability, and exactly the information the
consumer of the bridge needs. Tests need not be comparisons at data cells. -/
def Certificate (A B : Type) [Fintype A] [Fintype B] (α : X → ℝ) (β : Y → ℝ)
    (d : X → Y → ℝ) (bad : X → Y → A → B → Bool) (s : ℝ) : Prop :=
  ∃ (U V : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype V) (_ : DecidableEq V)
    (p : ℝ) (m : X → Y → A → B → ℝ), Nonempty (Transfer U V p α β m) ∧
      s ≤ p ∧ p ≤ 1 ∧ ∀ x y, mass (m x y) (bad x y) ≤ d x y * (1-p)

#print axioms Transfer.unit_norm
#print axioms Transfer.unit_eval

end MIPStar.Connes.Dinur.BridgeJoin
