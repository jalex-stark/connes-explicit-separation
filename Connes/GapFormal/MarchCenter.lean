import Connes.GapFormal.MarchScheme

/-! costshift.tex. Midpoint identity for any coarse measurement. -/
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

variable {A B ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (v : ι → ℂ)

variable [DecidableEq B] (f : A → B)

/-- Write a grouped outcome as a diagonal indicator (sec:freegame). -/
lemma part_diag (b : B) : BridgeHybrid.part M f b = diag M (fun a => if f a = b then 1 else 0) := by
  unfold BridgeHybrid.part diag
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

/-- Evaluate its squared norm by summing matching atoms (sec:freegame). -/
lemma part_sq (b : B) : N₂ (BridgeHybrid.part M f b *ᵥ v) =
    ∑ a, if f a = b then N₂ (M.E a *ᵥ v) else 0 := by
  rw [part_diag,diag_sq]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = b <;> simp [h]

variable [DecidableEq A] (z : A)

/-- The squared error on all outcomes except one (sec:freegame). -/
def other := ∑ a, if a = z then 0 else N₂ (M.E a *ᵥ v)

/-- Probability mass outside a chosen outcome is nonnegative (sec:freegame). -/
lemma other_nn : 0 ≤ other M v z := by
  exact sum_nonneg fun _ _ => by split; exact le_rfl; exact sq_nonnegative _

/-- Coefficient one at the chosen outcome and one half elsewhere (sec:freegame). -/
def mid (z a : A) : ℝ := if a = z then 1 else 1/2
/-- Diagonal operator of the midpoint coefficients (sec:freegame). -/
def center := diag M (mid z)

/-- The squared distance from a matching group to the midpoint is a quarter of the outside mass
(sec:freegame). -/
lemma midway :
    N₂ ((BridgeHybrid.part M f (f z) - center M z) *ᵥ v) = other M v z/4 := by
  rw [part_diag,center,← diag_sub,diag_sq,other,Finset.sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a = z
  · subst a
    simp [mid]
  simp only [mid,if_neg h]
  split <;> ring

omit [DecidableEq A] in
/-- Compute grouped outside mass by summing the original missed outcomes (sec:freegame). -/
lemma missed [Fintype B] (b : B) :
    other (group M f) v b = ∑ a, if f a = b then 0 else N₂ (M.E a *ᵥ v) := by
  unfold other
  simp only [group,part_sq]
  simp_rw [Finset.ite_zero_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a)]
  · simp
  · intro i _ h
    simp only [if_neg (Ne.symm h),ite_self]
  simp

#print axioms part_sq
#print axioms midway
#print axioms missed
end MIPStar.GapFormal.ScalePrice.Travel
