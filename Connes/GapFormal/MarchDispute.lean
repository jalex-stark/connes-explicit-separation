import Connes.GapFormal.MarchRisk

/-! costshift.tex. Opposite array norm versus the dispute probability. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)

/-- A pair of commuting projections evaluates their cross term as a squared norm (sec:freegame). -/
lemma orthopair (h : Apart M N) (a : A) (b : B) :
    N₂ (M.E a *ᵥ N.E b *ᵥ v) = ip (M.E a *ᵥ v) (N.E b *ᵥ v) := by
  rw [sq_proj,commute_vec v (h a b),ip_adj,proj_star,mulVec_mulVec,N.proj,
    commute_vec v (h a b).symm,ip_adj',proj_star]

variable [DecidableEq A]

/-- The selected mass and missed mass sum to total energy (sec:freegame). -/
lemma complementary (M : Projectors A ι) (a : A) :
    other M v a + N₂ (M.E a *ᵥ v) = N₂ v := by
  rw [← total M v,separate (fun b => N₂ (M.E b *ᵥ v)) a]
  rfl

/-- Relate squared distance between opposite projected arrays to mismatch (sec:freegame). -/
lemma opposite {P : Projectors A ι} (h : Apart M P) :
    ∑ a, N₂ (M.E a *ᵥ v - P.E a *ᵥ v) = 2*risk M P v mismatch := by
  have d : risk M P v mismatch + ∑ a, ip (M.E a *ᵥ v) (P.E a *ᵥ v) = N₂ v := by
    rw [dispute,← sum_add_distrib]
    simp only [← orthopair v h,complementary,total]
  simp only [sq_sub,sum_sub_distrib,sum_add_distrib,total,← mul_sum]
  linarith only [d]

#print axioms orthopair
#print axioms opposite
end MIPStar.GapFormal.ScalePrice.Travel
