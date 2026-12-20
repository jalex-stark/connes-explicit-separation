import Connes.GapFormal.DecodeClosest

/-! costrank.tex. Bound the value at f by the two largest report weights. -/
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

variable [Nontrivial B] (q : Draw ι) (φ : ι → B → A) (f : ι → A) (p : Draw B)


/-- Collision gain from a particular observation (sec:directions). -/
def extra (i : ι) := mass (p.map (φ i)).w - mass p.w
/-- Average collision gain over observations (sec:directions). -/
def delta := q.E (extra φ p)

/-- Use the leading weight on a hit and the second weight elsewhere (sec:directions). -/
def tier (i : ι) := second p + (top p-second p)*
  (if φ i (champion p.w) = f i then 1 else 0)

omit [Fintype ι] in
/-- Bound the mass at a specified value by the applicable weight and root excess
(sec:directions). -/
lemma home_local (i : ι) :
    (p.map (φ i)).w (f i) ≤ tier φ f p i + √(extra φ p i) := by
  apply class_bound
  · exact add_nonneg (p.pos _) (mul_nonneg (sub_nonneg.mpr (top_ge p))
      (by split <;> norm_num))
  · intro j hj
    unfold tier
    by_cases g : φ i (champion p.w) = f i
    · rw [if_pos g,mul_one,add_sub_cancel]
      exact peak p.w j
    · rw [if_neg g,mul_zero,add_zero]
      exact next_peak p.w (fun w => g ((congrArg (φ i) w.symm).trans hj))

/-- Average the bound in terms of the top two weights and best agreement (sec:directions). -/
theorem home_cost :
    home q φ f p ≤ top p * best q φ f + second p * (1-best q φ f) + √(delta q φ p) := by
  have k := q.mono (home_local φ f p)
  rw [q.add] at k
  have i : q.E (tier φ f p) ≤ top p * best q φ f + second p * (1-best q φ f) := by
    have h := mul_le_mul_of_nonneg_left (agrees_le q φ f (champion p.w))
      (sub_nonneg.mpr (top_ge p))
    unfold tier
    rw [q.add,q.scale,q.const]
    unfold agrees at h
    linarith only [h]
  exact k.trans (add_le_add i (avg_root q (extra φ p) (fun j => excess_pos p (φ j))))

#print axioms home_cost
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
