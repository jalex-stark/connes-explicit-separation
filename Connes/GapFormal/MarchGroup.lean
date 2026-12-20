import Connes.GapFormal.MarchBound

/-! costshift.tex. Successive readouts and diagonal multipliers. -/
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

variable {A B ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
    (M : Projectors A ι) (v : ι → ℂ)
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Pull a diagonal multiplier back through grouping (sec:freegame). -/
lemma diag_group (f : A → S) (e : S → ℝ) :
    diag (group M f) e = diag M (fun a => e (f a)) := by
  simp only [diag,group,BridgeHybrid.part,Finset.smul_sum,smul_ite,smul_zero]
  rw [sum_comm]
  simp

/-- Projective measurements coincide when all their effects coincide (sec:freegame). -/
lemma same_measure {P R : Projectors A ι} (h : ∀ a, P.E a = R.E a) : P = R := by
  cases P
  cases R
  congr 1
  exact funext h

/-- Successive grouping is grouping by the composite map (sec:freegame). -/
lemma regroup (f : A → S) (g : S → T) :
    group (group M f) g = group M (fun a => g (f a)) := by
  refine same_measure fun t => ?_
  change coarse (group M f) g t = coarse M (fun a => g (f a)) t
  rw [part_diag,diag_group,part_diag]

omit [Fintype S] in
/-- A grouped projection keeps each constituent effect and annihilates the others (sec:freegame). -/
lemma mul_part (f : A → S) (s : S) (a : A) :
    M.E a * coarse M f s = if f a = s then M.E a else 0 := by
  rw [part_diag,apply_diag]
  by_cases h : f a = s <;> simp [h]

/-- Evaluate a grouped diagonal multiplier on one original outcome (sec:freegame). -/
lemma mul_band (f : A → S) (g : S → ℝ) (a : A) :
    M.E a * diag (group M f) g = g (f a) • M.E a := by rw [diag_group,apply_diag]

/-- Pull a sign observable back through grouping (sec:freegame). -/
lemma obs_group (f : A → S) (e : S → Bool) :
    obs (group M f) e = obs M (fun a => e (f a)) :=
  diag_group M f (fun x => sgn (e x))

#print axioms regroup
#print axioms mul_part
#print axioms obs_group
end MIPStar.GapFormal.ScalePrice.Travel
