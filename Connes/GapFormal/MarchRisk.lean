import Connes.Dinur.BridgeHybrid.Opposite
import Connes.GapFormal.MarchOpposite

/-! costshift.tex. Reading either outcome through a classical function. -/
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
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]

/-- Enlarging a loss event can only increase its risk (sec:freegame). -/
lemma risk_mono (M : Projectors A ι) (N : Projectors B ι)
    {f g : A → B → Bool} (h : ∀ a b, f a b → g a b) :
    risk M N v f ≤ risk M N v g := by
  refine sum_le_sum fun b _ => sum_le_sum fun a _ => ?_
  by_cases e : f a b
  · simp [e,h a b e]
  rw [if_neg e]
  split
  · exact sq_nonnegative _
  exact le_rfl

/-- Read the first outcome through a deterministic map (sec:freegame). -/
lemma risk_left (M : Projectors A ι) (N : Projectors B ι)
    (f : A → S) (g : S → B → Bool) :
    risk (group M f) N v g = risk M N v (fun a b => g (f a) b) := by
  refine sum_congr rfl fun b _ => ?_
  simp only [group,part_sq,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (f a)]
  · simp
  · intro i _ h
    simp only [if_neg (Ne.symm h),ite_self]
  simp

/-- Read the second outcome through a deterministic map (sec:freegame). -/
lemma risk_right (h : Apart M N) (f : B → S) (g : A → S → Bool) :
    risk M (group N f) v g = risk M N v (fun a b => g a (f b)) := by
  rw [risk_symm _ (h.coarseR f),risk_left,risk_symm _ h.symm]

/-- Pull a comparison of two readouts back to the original outcomes (sec:freegame). -/
lemma readout (h : Apart M N) (f : A → S) (g : B → T) (loss : S → T → Bool) :
    risk (group M f) (group N g) v loss = risk M N v (fun a b => loss (f a) (g b)) := by
  rw [risk_left,risk_right _ h]

/-- Sum the missed conditional masses to obtain disagreement (sec:freegame). -/
lemma dispute [DecidableEq A] (M N : Projectors A ι) :
    risk M N v mismatch = ∑ a, other M (N.E a *ᵥ v) a := by
  simp only [risk,mismatch,decide_eq_true_eq,ne_eq,ite_not,other]

/-- Disagreement of commuting measurements is symmetric (sec:freegame). -/
lemma mis_symm {M N : Projectors S ι} (h : Apart M N) :
    risk M N v mismatch = risk N M v mismatch := by
  rw [risk_symm _ h]
  congr 1
  funext b a
  simp [mismatch,eq_comm]

#print axioms readout
#print axioms dispute
#print axioms mis_symm
end MIPStar.GapFormal.ScalePrice.Travel
