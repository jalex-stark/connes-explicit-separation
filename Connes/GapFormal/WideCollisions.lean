import Connes.GapFormal.WideMargin
import Connes.GapFormal.WideRank

/-! costrank.tex. Padded report collision and covariance budget. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

variable (ρ : Reports F)


/-- Bound the observed collision excess using the raw degree estimate (sec:directions). -/
lemma d_bound (q : Fintype.card F = 2^18) :
    (1-Grove.Raw.err)*(Lns).E (D ρ) ≤ Grove.Raw.err*rawLoss ρ := by
  have k (w : Lines F) : (1-Grove.Raw.err)*D ρ w ≤
      Grove.Raw.err*(1-(Par).E (fun t => mass (P ρ w t))) := by
    have e : (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w ≤
        Grove.Raw.err*(1-mass (ρ w).w) := by
      simp only [P_mass]
      exact random_excess (ρ w) (Par) readAt (small_collision q)
    rw [D_eq]
    linarith only [e]
  have i := (Lns).mono k
  rw [Draw.scale,Draw.scale,Draw.sub,Draw.const] at i
  rw [raw_moment]
  exact i

/-- Charge the within-line profile variation to excess collisions (sec:directions). -/
lemma internal_le : internalVar (P ρ) ≤ (Lns).E (D ρ) := by
  refine (Lns).mono fun w => ?_
  rw [D_eq]
  exact sub_le_sub_left (random_sorted (ρ w) (Par) readAt) _

/-- Reversing the two vectors preserves squared distance (sec:directions). -/
lemma reverse_dist (f g : A → ℝ) : Grove.Decode.dist f g = Grove.Decode.dist g f := by
  rw [Grove.Decode.dist_eq,Grove.Decode.dist_eq,inner_flip,add_comm (mass f)]

/-- The mean distance of incident profiles is bounded by raw directional change (sec:directions). -/
lemma dist_le : jointDist (U ρ) (P ρ) ≤ change ρ := by
  have i := incident (fun x w t => Grove.Decode.dist (pointLaw ρ x).w (localLaw ρ w t).w)
  unfold change price nearby
  simp only [reverse_dist (pointLaw ρ _).w] at i
  rw [i]
  refine (Lns).mono fun w => (Par).mono fun t => ?_
  refine le_trans (down_contract (left (Answer F) (pointLaw ρ (run w t)).w)
    (left (Answer F) (localLaw ρ w t).w)) ?_
  rw [left_dist,reverse_dist]

variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee)
include q h

/-- Verify the final covariance budget for the raw report law (sec:directions). -/
theorem cov_paid :
    2*gamma*cov (U ρ) (P ρ) ≤ 5/100 := by
  refine cov_price ((cov_lower _ _).trans (dist_le ρ)) h (change_nn ρ) (d_bound ρ q) ?_
  exact (cov_upper _ _ q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (internal_le ρ) (inv_nonneg.mpr slack_ok.le)))


#print axioms d_bound
#print axioms cov_paid
end MIPStar.GapFormal.ScalePrice.Wide
