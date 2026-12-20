import Connes.GapFormal.Anchors

/-! Dinur/paper/costreuse.tex. The detection bound for the symmetrical
law, handling the opposite physical order by a transposed vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype A] [Fintype T] [Fintype L]
  [Fintype F] [DecidableEq F] [Fintype X] [Fintype D] [Fintype R]

namespace Anchors
open Decoder
variable (d : Anchors A T L F)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : A → Projectors L ι) (Q : A → Projectors L κ) (u : ι × κ → ℂ)

omit [Fintype A] in
/-- Reversing the address order exchanges the players and transposes the state (sec:reuse). -/
lemma score_swap (z : T) :
    d.score P Q u (d.back z) = d.score Q P (Decoder.reverse u) z := by
  simp only [score,missL,missR,mismatch,d.twice,Stack.mismatch_event]
  let M := P (d.addr (d.back z))
  let N := Q (d.addr z)
  rw [left_event M N,right_event M N,left_event N M,right_event N M,
    add_comm (event u M N _)]
  congr 1
  · congr 1
    · exact (reversed_event M N u (fun _ j => !(d.ok (d.addr z) j))).symm
    · exact (reversed_event M N u (fun i _ => !(d.ok (d.addr (d.back z)) i))).symm
  · rw [← reversed_event]
    congr 1
    funext i j
    simp only [Stack.disagree,Bool.and_comm (d.ok (d.addr (d.back z)) j)]
    by_cases h : d.start z i = d.start (d.back z) j
    · simp [h]
    · simp [h,Ne.symm h]

end Anchors

namespace Decoder.Addresses
variable {Y I J Z : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Z]
  (d : Addresses X Y L L I J Z F)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : X ⊕ Y → Projectors L ι) (Q : X ⊕ Y → Projectors L κ) (u : ι × κ → ℂ)

/-- Apply address rejection and list detection in the original orientation (sec:reuse). -/
lemma first_order :
    W.γ*N₂ u ≤ d.α.E fun x => d.β.E fun y => d.p.E fun z =>
      d.anchors.score P Q u (false,x,y,z) := by
  have he := d.common (fun x => P (.inl x)) (fun y => Q (.inr y)) u
  simpa only [Anchors.score,Anchors.missL,Anchors.missR,Anchors.mismatch,anchors,
    Bool.not_false,Bool.false_eq_true,if_false,if_true,Sum.elim_inl,Sum.elim_inr,
    Draw.add,Draw.const] using he

/-- Average both orders to prove the common-vector detection estimate (sec:reuse). -/
theorem sound : d.anchors.Sound := by
  intro ι κ _ _ _ _ P Q u
  have h₁ := d.first_order P Q u
  have h₂ := d.first_order Q P (Decoder.reverse u)
  simp only [reversed,← Anchors.score_swap] at h₂
  change W.γ*N₂ u ≤ d.order.E _
  rw [order_E]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by rw [mul_two]; exact add_le_add h₁ h₂)

end Decoder.Addresses
#print axioms Anchors.score_swap
#print axioms Decoder.Addresses.sound
end MIPStar.GapFormal.ScalePrice
