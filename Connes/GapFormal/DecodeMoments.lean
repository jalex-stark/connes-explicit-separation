import Connes.GapFormal.DecodeData

/-! costrank.tex. Link scalar averages and uniform rank masses. -/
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


/-- Sorted report vectors preserve the scalar law's squared mass (sec:directions). -/
lemma P_mass (w : Line F) (t : F) : mass (P ρ w t) = mass (localLaw ρ w t).w := by
  unfold P profile
  rw [down_mass,left_mass]
  rfl

/-- Sorted point vectors preserve the point law's squared mass (sec:directions). -/
lemma U_mass (x : Point F) : mass (U ρ x) = mass (pointLaw ρ x).w := by
  rw [U,down_mass,left_mass]

/-- Raw loss is the complement of the mean report second moment (sec:directions). -/
lemma raw_moment : rawLoss ρ = 1-secondMoment (P ρ) := by
  have k := rotate fun w t => mass (localLaw ρ w t).w
  simp only [rawLoss,secondMoment,P_mass]
  exact congrArg (fun z => 1-z) k

/-- Raw collision loss is nonnegative (sec:directions). -/
lemma raw_nn : 0 ≤ rawLoss ρ := by
  apply sub_nonneg.mpr
  refine le_trans ((Pts).mono ?_) ((Pts).const 1).le
  intro x
  exact ((Par).mono (fun s => mass_cap (nearby ρ x s))).trans ((Par).const 1).le

/-- Mean directional change is nonnegative (sec:directions). -/
lemma change_nn : 0 ≤ change ρ := (Pts).nn fun _ => (Par).nn fun _ => dist_pos _ _

/-- Express charged loss using point and report second moments (sec:directions). -/
lemma tariff_moment :
    tariff ρ = 1-secondMoment (P ρ) +
      gamma*(secondMoment (P ρ) - (Pts).E (fun x => mass (U ρ x))) := by
  have k := loss_eq ρ
  rw [loss,raw_moment] at k
  simp only [tariff,raw_moment,U_mass,gamma]
  linarith only [k]

/-- Compute a line's collision excess from its two squared masses (sec:directions). -/
lemma D_eq (w : Line F) :
    D ρ w = (Par).E (fun t => mass (P ρ w t))-mass (ρ w).w := by
  unfold D delta extra
  rw [Draw.sub,Draw.const]
  simp only [P_mass]
  rfl

#print axioms tariff_moment
#print axioms D_eq
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
