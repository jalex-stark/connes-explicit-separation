import Connes.GapFormal.FlowDomain

/-! costrest.tex, retained correction for an individual pinching.
Average over the hidden point and the conditional direction. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {T : Op ι} (a : 0 ≤ T) (Y : Op ι)

/-- Average a scalar quantity over primary line measurements (sec:inspect). -/
def readings (f : Projectors F ι → ℝ) :=
  (Pts).E fun x => (S.lines x).E fun l => f (S.P x l)

/-- Average the deficit after pinching (sec:inspect). -/
def correction (T : Op ι) := readings S fun P => spectral deficit (pinch P T)

/-- Pair the pinched shortfall with a proposed change (sec:inspect). -/
def saved := readings S fun P => tr (fc (pinch_pos P a) shortfall * pinch P Y)

/-- The line average preserves scalar inequalities (sec:inspect). -/
lemma readings_mono {f g : Projectors F ι → ℝ} (e : ∀ P, f P ≤ g P) :
    readings S f ≤ readings S g :=
  Draw.mono _ fun _ => Draw.mono _ fun _ => e _

include a in
/-- The averaged deficit is no larger than the initial deficit (sec:inspect). -/
lemma correction_le : correction S T ≤ spectral deficit T := by
  have h := readings_mono S (fun P => deficit_pinch a P)
  simpa only [correction,readings,Draw.const] using h

/-- The averaged deficit is nonnegative (sec:inspect). -/
lemma correction_nn (T : Op ι) (p : 0 ≤ T) : 0 ≤ correction S T := by
  refine Draw.nn _ fun x => Draw.nn _ fun l => ?_
  dsimp only
  rw [spectral_eq (pinch_pos (S.P x l) p)]
  apply positive
  rw [← map_zero (fc (pinch_pos (S.P x l) p))]
  exact fc_le _ fun i => sq_nonneg _

omit [Nonempty F] in
/-- A perturbation passes linearly through pinching (sec:inspect). -/
lemma pinch_shift (P : Projectors F ι) (s : ℝ) :
    pinch P (T+s • Y) = pinch P T + s • pinch P Y := by
  simp only [pinch,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    sum_add_distrib,Finset.smul_sum]

/-- Bound the perturbed correction using the saved term and a squared remainder (sec:inspect). -/
lemma correction_shift (s : ℝ) (b : 0 ≤ T+s • Y) :
    correction S (T+s • Y) ≤ correction S T - 2*s*saved S a Y + s^2*sqF Y := by
  have h (P : Projectors F ι) :
      spectral deficit (pinch P (T+s • Y)) ≤ spectral deficit (pinch P T) -
        2*s*tr (fc (pinch_pos P a) shortfall * pinch P Y) + s^2*sqF Y := by
    have e := deficit_trace (pinch_pos P a) (pinch_pos P b)
    rw [pinch_shift,add_sub_cancel_left,Matrix.mul_smul,tr_smul,Block.sq_scale] at e
    rw [pinch_shift]
    linarith only [e,mul_le_mul_of_nonneg_left (pinch_sq P Y) (sq_nonneg s)]
  simpa only [readings,correction,saved,Draw.add,Draw.sub,Draw.scale,Draw.const] using
    readings_mono S h

#print axioms correction_le
#print axioms correction_shift
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
