import Connes.GapFormal.WideSigned

/-! costrank.tex. The nearest words to pointwise modes have low mean disagreement. -/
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


/-- Derive the signed rank inequality from the raw tariff threshold (sec:directions). -/
theorem rank_ineq (h : tariff ρ ≤ fee) :
    1-2*fee ≤ signedMean (Lns) (bs ρ) (ls ρ) (ws ρ)+2*gamma*cov (U ρ) (P ρ) := by
  rw [tariff_moment] at h
  have i : (Pts).E (fun x => mass (U ρ x)) ≤
      Grove.Decode.inner (meanV (Pts) (U ρ)) (Z ρ)+cov (U ρ) (P ρ) := by
    rw [cov,Z,add_sub_cancel]
    exact joint_ge ρ
  have k := rank_main h i (rank_cap ρ) (shape_mass _ (z_shape ρ)) (rank_jensen ρ)
  have b : spread (Z ρ) = (Lns).E (bs ρ) := spread_mean (Lns) (R ρ)
  have l : rest (Z ρ) = (Lns).E (ls ρ) := rest_mean (Lns) (R ρ)
  rw [b,l] at k
  exact k

/-- The pointwise modes are within .172 mean disagreement of their nearest reports
(sec:directions). -/
theorem modes (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee) :
    (Lns).E (errLine (mode ρ)) < 172/1000 := by
  by_contra! he
  refine incompatible (rank_ineq ρ h) (cov_paid ρ q h) (signed_small ρ q h ?_)
  unfold errLine at he
  rw [Draw.sub,Draw.const] at he
  unfold ss affinity Grove.Decode.limit
  rw [Draw.sub,Draw.scale,Draw.const]
  linarith only [he]


#print axioms rank_ineq
#print axioms modes
end MIPStar.GapFormal.ScalePrice.Wide
