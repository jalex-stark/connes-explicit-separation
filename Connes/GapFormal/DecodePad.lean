import Connes.GapFormal.DecodeMatch

/-! costrank.tex. Padding and matching inequality for an arbitrary map. -/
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


/-- Pad the vector by zeros on the right summand (sec:directions). -/
def left (B : Type) (u : A → ℝ) : A ⊕ B → ℝ := Sum.elim u (fun _ => 0)

variable (u v : A → ℝ)

/-- Padding preserves total weight (sec:directions). -/
lemma left_sum : ∑ i, left B u i = ∑ i, u i := by
  simp [Fintype.sum_sum_type,left]

/-- Padding preserves squared mass (sec:directions). -/
lemma left_mass : mass (left B u) = mass u := by
  simp [mass,Fintype.sum_sum_type,left]

/-- Padding both vectors preserves the inner product (sec:directions). -/
lemma left_inner : inner (left B u) (left B v) = inner u v := by
  simp [inner,Fintype.sum_sum_type,left]

/-- Padding preserves squared distance (sec:directions). -/
lemma left_dist : dist (left B u) (left B v) = dist u v := by
  simp [dist,Fintype.sum_sum_type,left]

/-- Left padding also preserves squared mass (sec:directions). -/
lemma right_mass : mass (right (A:=B) u) = mass u := by
  simp [mass,Fintype.sum_sum_type,right]

variable (p : Draw B) (φ : B → A)

/-- Compare the original mass to the sorted pairing with its deterministic image
(sec:directions). -/
theorem sorted_map :
    mass p.w ≤ inner (down (left B (p.map φ).w)) (down (right (A:=A) p.w)) := by
  obtain ⟨e,he⟩ := match_max p φ
  refine le_trans ?_ (down_rearrange _ _ e)
  rw [Fintype.sum_sum_type]
  simp only [left,Sum.elim_inr,Sum.elim_inl,zero_mul,sum_const_zero,add_zero]
  change mass p.w ≤ (p.map φ).E (fun i => right p.w (e (Sum.inl i)))
  rw [p.map_E]
  exact sum_le_sum fun j _ => by rw [pow_two]; exact mul_le_mul_of_nonneg_left (he j) (p.pos j)

#print axioms sorted_map
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
