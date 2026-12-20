import Connes.Dinur.BridgePath.Rms
import Connes.Dinur.BridgePath.Square

/-! Conversion of a per-outcome sign frequency cap into an RMS step cost.
Ordinary rows use the full law. The bottom row is handled label by label. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgePath
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder

/-- First select a label, then a residual mask at this label. -/
structure Law (L R : Type) [Fintype L] [Fintype R] where
  π : L → ℝ
  μ : L → R → ℝ
  πnn : ∀ l, 0 ≤ π l
  μnn : ∀ l r, 0 ≤ μ l r
  πsum : ∑ l, π l = 1
  μsum : ∀ l, ∑ r, μ l r = 1

variable {L R Ω A B ι κ : Type} [Fintype L] [Fintype R] [Fintype Ω]

namespace Law
variable (ν : Law L R)

def weight (z : L × R) : ℝ := ν.π z.1 * ν.μ z.1 z.2

theorem nn (z : L × R) : 0 ≤ ν.weight z := mul_nonneg (ν.πnn _) (ν.μnn _ _)

theorem total : ∑ z, ν.weight z = 1 := by
  simp only [weight, Fintype.sum_prod_type, ← Finset.mul_sum, ν.μsum, mul_one, ν.πsum]

theorem conditional (F : L × R → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l, rms (ν.μ l) (fun r => F (l,r)) ≤ t) : rms ν.weight F ≤ t := by
  apply (Real.sqrt_le_left ht).mpr
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ l, ν.π l * t^2 := by
      refine sum_le_sum fun l _ => ?_
      have hl := pow_le_pow_left₀ (rms_nonneg _ _) (h l) 2
      rw [rms_sq (ν.μnn l)] at hl
      simpa only [weight, mul_assoc, Finset.mul_sum] using mul_le_mul_of_nonneg_left hl (ν.πnn l)
    _ = t^2 := by rw [← Finset.sum_mul, ν.πsum, one_mul]

end Law

/-- A classical, outcome-by-outcome statement about masks. On successes the
signs always agree. Even on failures the measured fraction is at most k. -/
def SignBound (w : Ω → ℝ) (f : Ω → A → Bool) (g : Ω → B → Bool)
    (bad : A → B → Bool) (k : ℝ) : Prop :=
  ∀ a b, (∑ o, if f o a ^^ g o b then w o else 0) ≤ if bad a b then k else 0

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

theorem average_sign (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    {w : Ω → ℝ} {f : Ω → A → Bool} {g : Ω → B → Bool} {bad : A → B → Bool} {k : ℝ}
    (cap : SignBound w f g bad k) :
    (∑ o, w o * event v P Q (fun a b => f o a ^^ g o b)) ≤ k * event v P Q bad := by
  simp only [event, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  refine sum_le_sum fun b _ => ?_
  have h := mul_le_mul_of_nonneg_right (cap a b) (pair_nn v (P.pos a) (Q.pos b))
  simpa only [Finset.sum_mul, ite_mul, zero_mul, mul_ite, mul_zero] using h

/-- Pass from an outcome sign cap and an event norm bound to the charged
RMS cost. In particular no normalization of v is assumed. -/
theorem average_step (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    {w : Ω → ℝ} (f : Ω → A → Bool) (g : Ω → B → Bool) {bad : A → B → Bool} {k t : ℝ}
    (cap : SignBound w f g bad k) (hk : 0 ≤ k) (loss : Real.sqrt (event v P Q bad) ≤ t) :
    rms w (fun o => Board.term v (joint P Q (f o) (g o))) ≤ 2 * Real.sqrt k * t := by
  have ht : 0 ≤ t := (Real.sqrt_nonneg _).trans loss
  have h := (Real.sqrt_le_left ht).mp loss
  apply (Real.sqrt_le_left (by positivity : 0 ≤ 2 * Real.sqrt k * t)).mpr
  simp only [Board.term, joint, sign_cost, mul_left_comm (w _) (4 : ℝ), ← Finset.mul_sum]
  have h' := (average_sign v P Q cap).trans (mul_le_mul_of_nonneg_left h hk)
  exact (mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ 4 by norm_num)).trans_eq
    (by rw [mul_pow, mul_pow, Real.sq_sqrt hk]; ring)

theorem conditional_step (ν : Law L R) (v : L → ι × κ → ℂ) (P : L → Projectors A ι)
    (Q : Projectors B κ) (f : L × R → A → Bool) (g : L × R → B → Bool)
    {bad : L → A → B → Bool} {k t : ℝ}
    (cap : ∀ l, SignBound (ν.μ l) (fun r => f (l,r)) (fun r => g (l,r)) (bad l) k)
    (hk : 0 ≤ k) (ht : 0 ≤ t)
    (loss : ∀ l, Real.sqrt (event (v l) (P l) Q (bad l)) ≤ t) :
    rms ν.weight (fun z => Board.term (v z.1) (joint (P z.1) Q (f z) (g z))) ≤
      2 * Real.sqrt k * t := by
  apply ν.conditional _ (by positivity)
  intro l
  exact average_step (v l) (P l) Q (fun r => f (l,r)) (fun r => g (l,r)) (cap l) hk (loss l)

#print axioms average_step
#print axioms conditional_step
end MIPStar.Connes.Dinur.BridgePath
