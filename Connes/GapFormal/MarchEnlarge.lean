import Connes.GapFormal.MarchThree

/-! costshift.tex. Drop the selected-block condition after character averaging. -/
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

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

/-- Sum the projected masses of all failing block tests (sec:freegame). -/
def aux :=
  ∑ i, ∑ u, if K.bad i u (K.test i z) then N₂ (X.E u *ᵥ cell K J z i *ᵥ v) else 0

/-- The total auxiliary failure mass is nonnegative (sec:freegame). -/
lemma aux_nn : 0 ≤ aux K J X v z := by
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

/-- Remove the choice of a particular failing block after averaging signs (sec:freegame). -/
lemma enlarge :
    (U V).E (fun k => ∑ u, N₂ (piece K J X v z k u)) ≤ 2*aux K J X v z := by
  rw [Draw.sum,aux,sum_comm (f:=fun i u =>
    if K.bad i u (K.test i z) then N₂ (X.E u *ᵥ cell K J z i *ᵥ v) else 0),mul_sum]
  refine sum_le_sum fun u _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (single_le_sum (f:=fun i =>
    if K.bad i u (K.test i z) then N₂ (X.E u *ᵥ cell K J z i *ᵥ v) else 0)
    (fun _ _ => by dsimp only; split; exact sq_nonnegative _; exact le_rfl) (mem_univ (pick K z u)))
    (by norm_num : (0 : ℝ) ≤ 2))
  by_cases h : K.bad (pick K z u) u (K.test (pick K z u) z)
  · simp only [piece,sq_scale,Draw.scale',if_pos h]
    exact mul_le_mul_of_nonneg_right (sign_diff K z.1 u z.2) (sq_nonnegative _)
  simp only [piece,delta,picked K z u h,sub_self,zero_smul,zero,Draw.const,if_neg h,mul_zero]
  exact le_rfl

#print axioms enlarge
end MIPStar.GapFormal.ScalePrice.Travel
