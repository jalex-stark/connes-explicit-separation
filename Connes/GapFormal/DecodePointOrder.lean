import Connes.GapFormal.DecodeHeads

/-! costrank.tex, eq:rank. Order comparisons conditional on the point. -/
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


/-- The padded point law is the mean of padded directional laws (eq:rank). -/
lemma padded_mean (x : Point F) : left (Word F) (pointLaw ρ x).w =
    meanV (Par) (fun s => left (Word F) (nearby ρ x s).w) := by
  funext i
  cases i with
  | inl _ => rfl
  | inr _ => exact ((Par).const 0).symm

/-- Compare sorted point and incident vectors against any decreasing reference (eq:rank). -/
lemma point_major (x : Point F) (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    inner (U ρ x) z ≤
    (Par).E fun s => inner (P ρ (name x s) (x 0)) z := by
  rw [U,padded_mean]
  exact major (Par) _ z h

/-- Test the conditional comparison with the point vector itself (eq:rank). -/
lemma point_joint (x : Point F) :
    mass (U ρ x) ≤
    (Par).E fun s => inner (U ρ x) (P ρ (name x s) (x 0)) := by
  have k := (Par).mono fun s => down_inner (left (Word F) (pointLaw ρ x).w)
    (left (Word F) (nearby ρ x s).w)
  simp only [left_inner] at k
  rw [inner_avg] at k
  change inner (pointLaw ρ x).w (pointLaw ρ x).w ≤ _ at k
  rw [inner_self] at k
  rw [U_mass]
  exact k

/-- The joint incidence pairing dominates average squared point mass (eq:rank). -/
lemma joint_ge : (Pts).E (fun x => mass (U ρ x)) ≤ jointMean (U ρ) (P ρ) := by
  have k := incident fun x w => inner (U ρ x) (P ρ w (x 0))
  simp only [param] at k
  exact ((Pts).mono (point_joint ρ)).trans k.le

#print axioms point_major
#print axioms joint_ge
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
