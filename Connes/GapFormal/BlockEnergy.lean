import Connes.GapFormal.BlockCard
import Connes.GapFormal.RampTriangle

/-! costscaleprice.tex. Change the point mean to the global mean only
in the energy term. -/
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

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

open Bill
variable {Q : Grid}

variable [Field F] (S : Scan F ι) {H : Op ι} (h : 0 ≤ H)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

open Real

/-- The between-point variance is nonnegative (sec:scaleprice). -/
lemma between_nn (u : ℝ) : 0 ≤ betweenPt S h u := mpos _ _
/-- The energy of the point means is nonnegative (sec:scaleprice). -/
lemma at_nn (u : ℝ) : 0 ≤ atEnergy S h u := Draw.nn _ fun _ => Draw.nn _ fun _ => sqF_nn _
/-- The within-point variance is nonnegative (sec:scaleprice). -/
lemma within_nn (u : ℝ) : 0 ≤ withinPt S h u := Draw.nn _ fun _ => mpos _ _

omit [Field F] in
/-- The mean cutoff at each point is positive (sec:scaleprice). -/
lemma at_pos (x : Point F) (u : ℝ) : 0 ≤ atPoint S h x u :=
  mix_nn (S.lines x).pos _ fun _ => cut_nn _ u

/-- The full mean cutoff is positive (sec:scaleprice). -/
lemma total_pos (u : ℝ) : 0 ≤ Ramp.total S h u :=
  mix_nn (Pts).pos _ fun x => at_pos S h x u

omit [Field F] in
/-- Moving a matrix increases root off-diagonal energy by at most the distance (sec:scaleprice). -/
lemma shift (P : Projectors F ι) (U V : Op ι) :
    √(sqF (off P V)) ≤ √(sqF (off P U)) + √(sqF (U-V)) := by
  have l : sqF (off P (U-V)) ≤ sqF (U-V) := by
    rw [off_sq]; exact sub_le_self _ (sqF_nn _)
  have e := Stack.vector_add (HS.flat (off P U)) (HS.flat (-(off P (U-V))))
  have v : HS.flat (off P U) + HS.flat (-(off P (U-V))) = HS.flat (off P V) := by
    change HS.flat (off P U-off P (U-V)) = HS.flat (off P V)
    rw [off,off,pinch_sub,off]
    congr 1
    abel
  rw [v,flat_sq,flat_sq,flat_sq,neg_sq] at e
  exact (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans
    (add_le_add le_rfl (sqrt_le_sqrt l))

/-- Pass from one point mean to the full mean in its conditional energy (sec:scaleprice). -/
lemma shift_point (u : ℝ) (x : Point F) :
    √((S.lines x).E (fun l => sqF (off (S.P x l) (Ramp.total S h u)))) ≤
    √((S.lines x).E (fun l => sqF (off (S.P x l) (atPoint S h x u)))) +
      √(sqF (atPoint S h x u-Ramp.total S h u)) := by
  simpa only [Draw.const] using (S.lines x).lift_add
    (fun l => shift (S.P x l) (atPoint S h x u) (Ramp.total S h u))
    (fun _ => sqF_nn _) (fun _ => sqF_nn _)

/-- Pay for changing all point means by the between-point variance (sec:scaleprice). -/
lemma shift_total (u : ℝ) :
    √(energy S (Ramp.total S h u)) ≤ √(atEnergy S h u) + √(betweenPt S h u) := by
  rw [energy_off S (total_pos S h u).posSemidef.isHermitian.eq,betweenPt,← centered]
  exact (Pts).lift_add (shift_point S h u) (fun _ => Draw.nn _ fun _ => sqF_nn _)
    (fun _ => sqF_nn _)

/-- Integrate the change of the mean in the energy estimate (sec:scaleprice). -/
lemma move_energy (Q : Grid) :
    √(Q.normInt (fun u => energy S (Ramp.total S h u))) ≤
      √(Q.normInt (atEnergy S h)) + √(Q.normInt (betweenPt S h)) :=
  Q.lift (shift_total S h) (at_nn S h) (between_nn S h)

#print axioms move_energy
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
