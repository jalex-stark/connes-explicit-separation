import Connes.GapFormal.MarchDispute

/-! costshift.tex. Changing a sequential measurement before projecting a loss event. -/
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

omit [DecidableEq ι] in
/-- Insert an intermediate vector under a Boolean loss mask (sec:freegame). -/
lemma mask_step (f : Bool) (x y : ι → ℂ) :
    (if f then N₂ x else 0) ≤ (√(N₂ (x-y)) + √(if f then N₂ y else 0))^2 := by
  split
  · exact split x y
  exact sq_nonneg _

/-- Sum the masked comparison over the projection outcomes (sec:freegame). -/
lemma mask (M : Projectors A ι) (x y : ι → ℂ) (f : A → Bool) :
    (∑ a, if f a then N₂ (M.E a *ᵥ x) else 0) ≤
    (√(N₂ (x-y))+√(∑ a, if f a then N₂ (M.E a *ᵥ y) else 0))^2 := by
  have h := Signal.sum_triangle
    (fun a => sq_nonnegative (M.E a *ᵥ x - M.E a *ᵥ y))
    (fun a => show 0 ≤ if f a then N₂ (M.E a *ᵥ y) else 0 by
      split; exact sq_nonnegative _; exact le_rfl)
    (fun a => mask_step (f a) (M.E a *ᵥ x) (M.E a *ᵥ y))
  simp only [← mulVec_sub,total] at h
  exact (sqrt_le_iff.mp h).2

/-- Transfer one side of the event using the mismatch of the two readings (sec:freegame). -/
lemma transfer [DecidableEq B] (M : Projectors A ι) {R : Projectors B ι}
    (h : Apart N R) (f : A → B → Bool) :
    √(risk M N v f) ≤ √(2*risk N R v mismatch) + √(risk M R v f) := by
  rw [← opposite v h,risk,risk]
  exact Signal.sum_triangle
    (fun b => sq_nonnegative (N.E b *ᵥ v - R.E b *ᵥ v))
    (fun _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl)
    (fun b => mask M (N.E b *ᵥ v) (R.E b *ᵥ v) (fun a => f a b))

#print axioms transfer
end MIPStar.GapFormal.ScalePrice.Travel
