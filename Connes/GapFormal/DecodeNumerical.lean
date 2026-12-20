import Connes.GapFormal.DecodeCollisions

/-! costrank.tex. Covariance and signed bounds at the decoder threshold. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable (ρ : Reports F)


variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ θ)
include q h

/-- Pay for the actual covariance at the decoder threshold (sec:directions). -/
theorem cov_paid [CharP F 2] :
    2*gamma*cov (U ρ) (P ρ) ≤ 1003/100000 := by
  refine cov_price ((cov_lower _ _).trans (dist_le ρ)) h (raw_nn ρ) (d_bound ρ q) ?_
  exact (cov_upper _ _ q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (internal_le ρ) (inv_nonneg.mpr slack_ok.le)))

/-- Bound the averaged signed expression when mean affinity is below the cutoff (sec:directions). -/
theorem signed_small (k : (Lns).E (ss ρ) ≤ limit) :
    signedMean (Lns) (bs ρ) (ls ρ) (ws ρ) < 9/1000 := by
  have w : rawLoss ρ ≤ θ := (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 433/100) (change_nn ρ))).trans h
  refine average_signed _ _ _ _ _ _ (fun i => (r_shape ρ i).bp)
    (fun i => (r_shape ρ i).lp) (fun i => add_nonneg Grove.h_pos.le
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sqrt_nonneg _)))
    (fun i => (r_shape ρ i).lu) ?_ ?_ ?_
    (root_price _ _ (d_pos ρ) w (d_bound ρ q)) k
  · intro i
    unfold ss affinity
    linarith only [best_cap (Par) readAt (mode ρ ∘ run i)]
  · exact fun i => alt2 (Par) readAt (mode ρ ∘ run i) (ρ i) Grove.h_pos.le (small_collision q)
  · exact fun i => alt1 (Par) readAt (mode ρ ∘ run i) (ρ i)

#print axioms cov_paid
#print axioms signed_small
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
