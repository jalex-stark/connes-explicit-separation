import Connes.GapFormal.MarchLocal

/-! costshift.tex. Commuting measurements in the joint player space. -/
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

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)

/-- All pairs of outcomes commute. In the application they act on opposite tensor factors
(sec:freegame). -/
def Apart (M : Projectors A ι) (N : Projectors B ι) :=
  ∀ a b, Commute (M.E a) (N.E b)

/-- Commutation of two measurement families is symmetric (sec:freegame). -/
theorem Apart.symm (h : Apart M N) : Apart N M := fun b a => (h a b).symm

omit [DecidableEq ι] in
/-- Exchange the order of commuting actions on a vector (sec:freegame). -/
lemma commute_vec {T W : Op ι} (h : Commute T W) :
    T *ᵥ W *ᵥ v = W *ᵥ T *ᵥ v := by rw [mulVec_mulVec,h.eq,mulVec_mulVec]

variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Group outcomes of the first commuting measurement (sec:freegame). -/
lemma Apart.coarseL (h : Apart M N) (f : A → S) : Apart (group M f) N := by
  intro s b
  change coarse M f s * N.E b = N.E b * coarse M f s
  rw [BridgeHybrid.part,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  split
  · exact (h a b).eq
  · simp

/-- Group outcomes of the second commuting measurement (sec:freegame). -/
lemma Apart.coarseR (h : Apart M N) (g : B → T) : Apart M (group N g) :=
  (h.symm.coarseL g).symm

/-- Preserve commutation when grouping both measurements (sec:freegame). -/
lemma Apart.coarsen (h : Apart M N) (f : A → S) (g : B → T) :
    Apart (group M f) (group N g) := (h.coarseL f).coarseR g

/-- A real diagonal multiplier commutes with the opposite outcomes (sec:freegame). -/
lemma Apart.mult (h : Apart M N) (f : A → ℝ) (b : B) :
    Commute (diag M f) (N.E b) := by
  change diag M f * N.E b = N.E b * diag M f
  rw [diag,Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun a _ => by rw [Matrix.smul_mul,Matrix.mul_smul,(h a b).eq]

/-- Cost of a binary event on a sequential pair. The later measurement comes first
(sec:freegame). -/
def risk (M : Projectors A ι) (N : Projectors B ι) (v : ι → ℂ) (f : A → B → Bool) :=
  ∑ b, ∑ a, if f a b then N₂ (M.E a *ᵥ N.E b *ᵥ v) else 0

/-- Comparison risk is nonnegative (sec:freegame). -/
lemma risk_nn (M : Projectors A ι) (N : Projectors B ι) (f : A → B → Bool) :
    0 ≤ risk M N v f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

/-- Exchange commuting measurements and transpose the comparison event (sec:freegame). -/
lemma risk_symm (h : Apart M N) (f : A → B → Bool) :
    risk M N v f = risk N M v (fun b a => f a b) := by
  rw [risk,risk,sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [commute_vec v (h a b)]

#print axioms Apart.coarsen
#print axioms Apart.mult
#print axioms risk_symm
end MIPStar.GapFormal.ScalePrice.Travel
