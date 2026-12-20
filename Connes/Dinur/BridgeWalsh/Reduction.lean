import Connes.Dinur.BridgeWalsh.Cross

/-! Restrict either end by a data predicate. Completion consists of retaining the
entire local outcome, even on strings different from the received question.
All extra winning terms are nonnegative. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

variable {A B U ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype U]

/-- Uniform-game bound in the precise form used by the Fourier reduction.
The state is arbitrary and need not be normalized. -/
def UniformBound (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : U → U → A → B → Bool) (v : ℝ) : Prop :=
  ∀ (x : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (L : U → Op ι) (R : U → Op κ), (∀ s, (L s)ᴴ * L s = 1) → (∀ t, (R t)ᴴ * R t = 1) →
    (∑ s, unif s * ∑ t, unif t * event ((L s ⊗ₖ R t) *ᵥ x) P Q (W s t)) ≤
      v * BridgeJoin.sq x

lemma sum_swap_pairs (f : U → U → A → B → ℝ) :
    (∑ s, ∑ t, ∑ a, ∑ b, f s t a b) = ∑ a, ∑ b, ∑ s, ∑ t, f s t a b := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := (univ : Finset (U × U))) (t := (univ : Finset (A × B)))
      (f := fun u o => f u.1 u.2 o.1 o.2))

lemma keep_matching (s : A → U) (t : B → U) (f : U → U → A → B → ℝ)
    (hf : ∀ u w a b, 0 ≤ f u w a b) :
    (∑ a, ∑ b, unif (s a) * unif (t b) * f (s a) (t b) a b) ≤
      ∑ u, unif u * ∑ w, unif w * ∑ a, ∑ b, f u w a b := by
  simp only [Finset.mul_sum, mul_assoc]
  rw [sum_swap_pairs]
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  refine le_trans ?_ (single_le_sum (f := fun u => ∑ w, unif u * (unif w * f u w a b))
    (fun u _ => sum_nonneg fun w _ => mul_nonneg (unif_nn _)
      (mul_nonneg (unif_nn _) (hf u w a b))) (mem_univ (s a)))
  exact single_le_sum (f := fun w => unif (s a) * (unif w * f (s a) w a b))
    (fun w _ => mul_nonneg (unif_nn _) (mul_nonneg (unif_nn _) (hf _ _ _ _))) (mem_univ (t b))

namespace Cell
variable [AddCommGroup U] (P R : Cell U A B ι κ) (H : Twist U)
  (hsym : ∀ u w, H.bit u w = H.bit w u) (hinj : Function.Injective H.bit)

def data (W : U → U → A → B → Bool) (a : A) (b : B) : Bool := W (P.s a) (P.t b) a b

include hsym hinj

theorem simulated (W : U → U → A → B → Bool) (x : ι × κ → ℂ) :
    event (P.cross R H *ᵥ x) P.row P.col (P.data W) ≤
      ∑ s, unif s * ∑ t, unif t *
        event (R.rot H s t *ᵥ (R.phase H *ᵥ x)) P.row P.col (W s t) := by
  let f (s t : U) (a : A) (b : B) : ℝ :=
    if W s t a b then
      pair (R.rot H s t *ᵥ (R.phase H *ᵥ x)) (P.row.E a) (P.col.E b) else 0
  have hf (s t : U) (a : A) (b : B) : 0 ≤ f s t a b := by
    unfold f
    split
    · exact pair_nn _ (P.row.pos a) (P.col.pos b)
    · exact le_rfl
  simpa only [event, data, f, P.block_probability R H hsym hinj, mul_ite, mul_zero] using
    keep_matching P.s P.t f hf

/-- L T* in the paper. The same statement with cells exchanged is M T. -/
theorem restricted {W : U → U → A → B → Bool} {v : ℝ} (h : UniformBound ι κ W v) :
    Small (P.win (P.data W) * P.cross R H) v := by
  intro x
  rw [← mulVec_mulVec, P.win_sq]
  refine (P.simulated R H hsym hinj W x).trans ?_
  have hu := h (R.phase H *ᵥ x) P.row P.col (R.left H) (R.right H)
    (R.left_unit H) (R.right_unit H)
  rw [sq_unit (R.phase_unit H)] at hu
  exact hu

/-- With T = R.cross P, the two conclusions are exactly TL and MT. -/
theorem both {W W' : U → U → A → B → Bool} {v : ℝ} (hv : 0 ≤ v)
    (hp : UniformBound ι κ W v) (hr : UniformBound ι κ W' v) :
    Small (R.cross P H * P.win (P.data W)) v ∧
    Small (R.win (R.data W') * R.cross P H) v := by
  refine ⟨?_, R.restricted P H hsym hinj hr⟩
  have h := (P.restricted R H hsym hinj hp).adjoint hv
  rw [conjTranspose_mul, P.cross_star R H hsym, P.win_star] at h
  exact h

end Cell
#print axioms Cell.simulated
#print axioms Cell.restricted
#print axioms Cell.both
end MIPStar.Connes.Dinur.BridgeWalsh
