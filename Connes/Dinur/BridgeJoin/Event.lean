import Connes.Dinur.BridgeJoin.Pair

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! A linear test on an unnormalised vector, used for every comparison
and every additional predicate in the trial. -/

variable {ι κ A B : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B]

def event (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (bad : A → B → Bool) : ℝ :=
  ∑ a, ∑ b, if bad a b then pair v (P.E a) (Q.E b) else 0

theorem event_nn (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (bad : A → B → Bool) : 0 ≤ event v P Q bad := by
  unfold event
  refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
  split
  · exact pair_nn _ (P.pos _) (Q.pos _)
  · exact le_rfl

theorem event_le (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (bad : A → B → Bool) : event v P Q bad ≤ sq v := by
  rw [← pair_one, ← P.sum, ← Q.sum, pair_sum_l]
  refine sum_le_sum fun a _ => ?_
  rw [pair_sum_r]
  refine sum_le_sum fun b _ => ?_
  split
  · exact le_rfl
  · exact pair_nn _ (P.pos _) (Q.pos _)

theorem event_factor (P : Projectors A ι) (Q : Projectors B κ)
    (bad : A → B → Bool) :
    ∃ D : Op (ι × κ), ∀ v : ι × κ → ℂ, event v P Q bad = sq (D *ᵥ v) := by
  let M : Op (ι × κ) := ∑ a, ∑ b, if bad a b then P.E a ⊗ₖ Q.E b else 0
  have hm : 0 ≤ M := by
    refine sum_nonneg fun a _ => sum_nonneg fun b _ => ?_
    split
    · exact ((P.pos a).posSemidef.kronecker (Q.pos b).posSemidef).nonneg
    · exact le_rfl
  obtain ⟨D,h⟩ : ∃ D : Op (ι × κ), M = Dᴴ * D := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm
  refine ⟨D, fun v => ?_⟩
  rw [sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← h]
  simp only [M, event, sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rfl
  · simp

theorem event_shift (v w : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (bad : A → B → Bool) :
    Real.sqrt (event v P Q bad) ≤ Real.sqrt (event w P Q bad) + Real.sqrt (sq (v - w)) := by
  have h := Real.sqrt_le_sqrt (event_le (v-w) P Q bad)
  refine le_trans ?_ (add_le_add_right h _)
  obtain ⟨D,hd⟩ := event_factor P Q bad
  simp only [hd, sq_norm, Real.sqrt_sq (norm_nonneg _), Matrix.mulVec_sub, WithLp.toLp_sub]
  exact norm_le_norm_add_norm_sub' _ _

#print axioms event_factor
#print axioms event_shift
end MIPStar.Connes.Dinur.BridgeJoin
