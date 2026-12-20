import Connes.GapFormal.DecodeRankCap

/-! costrank.tex, eq:rank and consequence at (4.33,.49). -/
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


/-- Low charged loss forces a lower bound on the signed mean plus covariance (eq:rank). -/
theorem rank_ineq (h : tariff ρ ≤ θ) :
    1-2*θ ≤ signedMean (Lns) (bs ρ) (ls ρ) (ws ρ)+2*gamma*cov (U ρ) (P ρ) := by
  rw [tariff_moment] at h
  have i : (Pts).E (fun x => mass (U ρ x)) ≤
      inner (meanV (Pts) (U ρ)) (Z ρ)+cov (U ρ) (P ρ) := by
    rw [cov,Z,add_sub_cancel]
    exact joint_ge ρ
  have k := rank_main h i (rank_cap ρ) (shape_mass _ (z_shape ρ)) (rank_jensen ρ)
  have b : spread (Z ρ) = (Lns).E (bs ρ) := spread_mean (Lns) (R ρ)
  have l : rest (Z ρ) = (Lns).E (ls ρ) := rest_mean (Lns) (R ρ)
  rw [b,l] at k
  exact k

/-- Minimum disagreement of a function on one line with a legal report (eq:rank). -/
def errLine (f : Point F → F) (w : Line F) :=
  1-best (Par) readAt (f ∘ run w)

/-- The pointwise modes are within .172 mean disagreement of their nearest reports (eq:rank). -/
theorem modes [CharP F 2] (q : Fintype.card F = 2^18) (h : tariff ρ ≤ θ) :
    (Lns).E (errLine (mode ρ)) < 172/1000 := by
  by_contra! he
  refine incompatible (rank_ineq ρ h) (cov_paid ρ q h) (signed_small ρ q h ?_)
  unfold errLine at he
  rw [Draw.sub,Draw.const] at he
  unfold ss affinity limit
  rw [Draw.sub,Draw.scale,Draw.const]
  linarith only [he]

#print axioms rank_ineq
#print axioms modes
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
