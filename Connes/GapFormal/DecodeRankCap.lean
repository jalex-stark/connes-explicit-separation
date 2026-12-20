import Connes.GapFormal.DecodePointOrder

/-! costrank.tex, eq:rank. Average majorization and the spread penalty. -/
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


/-- Compare the overall rank means against any decreasing reference (eq:rank). -/
lemma global_major (z : Rank (Alphabet F) → ℝ) (h : Antitone z) :
    inner (meanV (Pts) (U ρ)) z ≤ inner (Z ρ) z := by
  have k := (Pts).mono fun x => point_major ρ x z h
  rw [avg_inner,rotate (fun w t => inner (P ρ w t) z)] at k
  simp only [avg_inner] at k
  exact k

/-- Use the flattened reference vector to retain the leading rank penalty (eq:rank). -/
lemma rank_cap :
    inner (meanV (Pts) (U ρ)) (Z ρ) ≤ mass (Z ρ) -
      spread (Z ρ)*(spread (Z ρ)-(Lns).E (ws ρ))/2 := by
  rw [← head_diff]
  have k := flat_bound _ _ (global_major ρ _ (flat_desc _ (z_shape ρ)))
  linarith only [k]

/-- Apply the two-coordinate second moment bound to the actual rank profiles (eq:rank). -/
lemma rank_jensen :
    2*secondMoment (P ρ) ≥ 2*mass (Z ρ) +
    ((Lns).E (fun w => (bs ρ w)^2) - (spread (Z ρ))^2) +
    ((Lns).E (fun w => (ls ρ w)^2) - (rest (Z ρ))^2) :=
  (moment_pair (Lns) (R ρ)).trans
    (mul_le_mul_of_nonneg_left (group_mass (P ρ)) (by norm_num))

#print axioms rank_cap
#print axioms rank_jensen
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
