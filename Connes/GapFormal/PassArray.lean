import Connes.GapFormal.MarchLabels

/-! sec:packed. Distances with counting measure over seeds and summaries. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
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
open Travel

variable {V C ι : Type} [Fintype V] [Fintype C] [Fintype ι] [DecidableEq ι]

/-- Euclidean distance between arrays indexed by seeds and summaries (sec:packed). -/
def length (a b : V → C → ι → ℂ) := √(∑ s, ∑ c, N₂ (a s c - b s c))

omit [DecidableEq ι] in
/-- The array distance obeys the triangle inequality (sec:packed). -/
lemma triangle (a b d : V → C → ι → ℂ) :
    length a d ≤ length a b + length b d := by
  refine Signal.sum_triangle (fun _ => sum_nonneg fun _ _ => sq_nonnegative _)
    (fun _ => sum_nonneg fun _ _ => sq_nonnegative _) fun s => ?_
  refine (sqrt_le_iff.mp (Signal.sum_triangle
    (fun c => sq_nonnegative (a s c - b s c))
    (fun c => sq_nonnegative (b s c - d s c)) ?_)).2
  intro c
  rw [← chord_sq,← chord,← chord]
  exact pow_le_pow_left₀ (chord_nn _ _) (chord_triangle _ _ _) _

omit [DecidableEq ι] in
/-- The array distance is symmetric (sec:packed). -/
lemma reverse (a b : V → C → ι → ℂ) : length a b = length b a := by
  unfold length
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun c _ => ?_
  rw [← chord_sq,chord_symm,chord_sq]

/-- Project each vector of a seed array into its summary outcomes (sec:packed). -/
def see (M : V → Projectors C ι) (w : V → ι → ℂ) (s : V) (c : C) := (M s).E c *ᵥ w s

/-- Reading a common measurement preserves array distance (sec:packed). -/
lemma isometry (M : V → Projectors C ι) (v w : V → ι → ℂ) :
    length (see M v) (see M w) = √(∑ s, N₂ (v s - w s)) := by
  simp only [length,see,← mulVec_sub,total]

/-- Distance between two commuting readouts is given by their mismatch costs (sec:packed). -/
lemma across [DecidableEq C] {M N : V → Projectors C ι} (w : V → ι → ℂ)
    (h : ∀ s, Apart (M s) (N s)) :
    length (see M w) (see N w) = √2 * √(∑ s, risk (M s) (N s) (w s) mismatch) := by
  unfold length see
  simp only [opposite _ (h _),← mul_sum,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

#print axioms triangle
#print axioms across
end MIPStar.GapFormal.ScalePrice.Passage
