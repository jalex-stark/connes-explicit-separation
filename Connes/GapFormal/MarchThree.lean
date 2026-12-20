import Connes.GapFormal.MarchPiece

/-! costshift.tex specialized to the three active blocks of costpacked.tex, sec:packed. -/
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

/-- Pay for the selected displacement by summing the three midpoint costs (sec:packed). -/
lemma selected :
    ∑ u, N₂ (X.E u *ᵥ leftOver K J v z (pick K z u)) ≤ 3 * (other J v z / 4) := by
  calc
    _ ≤ ∑ u, ∑ i, N₂ (X.E u *ᵥ leftOver K J v z i) := by
      exact sum_le_sum fun u _ => single_le_sum (f:=fun i =>
        N₂ (X.E u *ᵥ leftOver K J v z i)) (fun _ _ => sq_nonnegative _) (mem_univ _)
    _ = _ := by
      rw [sum_comm]
      simp only [total,leftOver,cell,midway,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num

/-- Average each signed residual with the parity bound (sec:packed). -/
lemma integrated (u : V) :
    (U V).E (fun k => N₂ (residue K J X v z k u)) ≤
    4*N₂ (X.E u *ᵥ (branch J z.1 - center J z) *ᵥ v) +
    4*(U V).E (fun k => N₂ (X.E u *ᵥ deviation K J v z k)) +
    4*N₂ (X.E u *ᵥ leftOver K J v z (pick K z u)) := by
  refine ((U V).mono (fun k => residue_bound K J X v z k u)).trans ?_
  rw [Draw.add,Draw.add,Draw.const,Draw.scale,Draw.scale,Draw.scale']
  apply add_le_add le_rfl
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show 2*(U V).E (fun k => (delta K z k u)^2) ≤ 4 by
    unfold delta
    linarith only [sign_diff K z.1 u z.2]) (sq_nonnegative _)

/-- Bound the combined charge after using all three block comparisons (sec:packed). -/
lemma three :
    4*other (group J Prod.fst) v z.1 +
    (U V).E (fun k => ∑ u, N₂ (residue K J X v z k u)) ≤
    9*other J v z := by
  have h := sum_le_sum (s:=univ) (fun u _ => integrated K J X v z u)
  simp only [sum_add_distrib,← mul_sum,← Draw.sum,total,branch,midway] at h
  linarith only [h,charge K J v z,selected K J X v z]

#print axioms three
end MIPStar.GapFormal.ScalePrice.Travel
