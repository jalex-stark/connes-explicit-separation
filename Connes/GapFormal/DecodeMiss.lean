import Connes.GapFormal.RestoreAll

/-! costrank.tex, pointwise loss and normalized Hamming distance. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


/-- Indicator of a mismatch between two values (sec:directions). -/
def miss {X : Type} (x y : X) : ℝ := if x = y then 0 else 1

/-- The mismatch indicator is nonnegative (sec:directions). -/
lemma miss_nn {X : Type} (x y : X) : 0 ≤ miss x y := by unfold miss; split <;> norm_num
/-- The mismatch indicator is at most one (sec:directions). -/
lemma miss_cap {X : Type} (x y : X) : miss x y ≤ 1 := by unfold miss; split <;> norm_num
/-- The mismatch indicator is symmetric (sec:directions). -/
lemma miss_swap {X : Type} (x y : X) : miss x y = miss y x := by simp only [miss,eq_comm]

/-- Mismatch satisfies the triangle inequality (sec:directions). -/
lemma miss_tri {X : Type} (x y z : X) : miss x z ≤ miss x y + miss y z := by
  by_cases h : x = y
  · subst x
    simp [miss]
  · refine (miss_cap x z).trans ?_
    rw [miss,if_neg h]
    exact le_add_of_nonneg_right (miss_nn _ _)

/-- Normalized disagreement under a specified sampling law (sec:directions). -/
def apart (p : Draw B) (f g : B → A) := p.E fun i => miss (f i) (g i)

/-- Collision mass is at most the largest probability (sec:directions). -/
lemma below_top [Nontrivial A] (p : Draw A) : mass p.w ≤ top p := by
  rw [← atom_mass]
  exact (p.mono (peak p.w)).trans (p.const _).le

/-- An atom outside a specified class is bounded by its complement (sec:directions). -/
lemma outside (p : Draw A) {i j : A} (h : i ≠ j) : p.w i ≤ 1-p.w j :=
  le_sub_iff_add_le.mpr ((pair_le p.w p.pos h).trans p.total.le)

/-- The coarser two-class collision loss is bounded by the original loss (sec:directions). -/
lemma two_classes (p : Draw A) (j : A) :
    2*(1-p.w j)*(1-(1-p.w j)) ≤ 1-mass p.w := by
  have k (i : A) : p.w i ≤ (1-p.w j)+(if i = j then 1 else 0)*(2*p.w j-1) := by
    by_cases h : i = j
    · rw [if_pos h,h]; linarith
    · rw [if_neg h,zero_mul,add_zero]; exact outside p h
  have u := p.mono k
  rw [atom_mass,p.add,p.const,p.scale',atom_self] at u
  linarith only [u]

#print axioms miss_tri
#print axioms two_classes
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
