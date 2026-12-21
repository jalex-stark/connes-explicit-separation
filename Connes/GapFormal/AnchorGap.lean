import Connes.GapFormal.ThreeOrigins

/-! Dinur/paper/costprices.tex test B. The address on the decoder side
is selected before the hidden weight index. The involution swaps the two
address roles while preserving their weights (sec:prices). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype A] [Fintype T] [Fintype L]
  [Fintype F] [DecidableEq F] [Fintype X] [Fintype D] [Fintype R]

section

/-- T contains both old addresses, their order, and the weight seed. A is one address with its
type. The label L includes a failure outcome. -/
structure Anchors (A T L F : Type) [Fintype T] where
  sample : Draw T
  back : T → T
  addr : T → A
  ok : A → L → Bool
  start : T → L → F
  twice : ∀ z, back (back z) = z
  symm : ∀ f, sample.E (fun z => f (back z)) = sample.E f

namespace Anchors
variable (d : Anchors A T L F)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : A → Projectors L ι) (Q : A → Projectors L κ)

/-- Left failure projection for the selected address. -/
def missL (z : T) := Decoder.failL (κ:=κ) (P (d.addr z)) (d.ok (d.addr z))
/-- Right failure projection for the selected address. -/
def missR (z : T) := Decoder.failR (ι:=ι) (Q (d.addr z)) (d.ok (d.addr z))

/-- Disagreement of successful initial predictions at opposite addresses. -/
def mismatch (z : T) := Stack.mismatch (P (d.addr z)) (Q (d.addr (d.back z)))
  (d.ok (d.addr z)) (d.ok (d.addr (d.back z))) (d.start z) (d.start (d.back z))

/-- Sum of both failure energies and the successful disagreement energy. -/
def score (u : ι × κ → ℂ) (z : T) :=
  N₂ (d.missL P z *ᵥ u)+N₂ (d.missR Q (d.back z) *ᵥ u)+N₂ (d.mismatch P Q z *ᵥ u)

/-- Lower bound evaluated at an arbitrary common vector before the challenges are sampled. -/
def Sound : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (M : A → Projectors L I) (N : A → Projectors L K) (u : I × K → ℂ),
    W.γ*N₂ u ≤ d.sample.E (d.score M N u)

end Anchors

/-- Uniform coin for the physical ordering. -/
def coin := Draw.uniform Bool

/-- Compute a fair coin expectation by averaging its two outcomes. -/
lemma coin_E (f : Bool → ℝ) : coin.E f = (f false+f true)/2 := by
  simp only [coin,Draw.uniform,Draw.E,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

namespace Decoder.Addresses
variable {Y I J Z : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Z]
  (d : Addresses X Y L L I J Z F)

/-- Sample an orientation, both addresses and the common weight index. -/
def order : Draw (Bool × X × Y × Z) := coin.product (d.α.product (d.β.product d.p))

omit [Fintype L] [Fintype F] in
/-- Expand the order average over the two placements of the players. -/
lemma order_E (v : Bool × X × Y × Z → ℝ) :
    d.order.E v = (d.α.E (fun x => d.β.E fun y => d.p.E fun z => v (false,x,y,z))+
      d.α.E (fun x => d.β.E fun y => d.p.E fun z => v (true,x,y,z)))/2 := by
  simp only [order,Draw.product_E,coin_E]

/-- Turn the independent addresses and shared weight into reversible comparison prompts. -/
def anchors : Anchors (X ⊕ Y) (Bool × X × Y × Z) L F where
  sample := d.order
  back i := (!i.1,i.2)
  addr i := if i.1 then .inr i.2.2.1 else .inl i.2.1
  ok := Sum.elim (fun _ => d.s) (fun _ => d.t)
  start i := if i.1 then d.g i.2.1 i.2.2.1 i.2.2.2 else d.f i.2.1 i.2.2.1 i.2.2.2
  twice i := by simp
  symm v := by rw [order_E,order_E,add_comm]; rfl

omit [Fintype L] [Fintype F] in
/-- Rational component laws give rational probabilities for the comparison prompts. -/
theorem rational (a : FiniteOdds d.α) (b : FiniteOdds d.β) (c : FiniteOdds d.p) :
    FiniteOdds d.anchors.sample :=
  (FiniteOdds.uniform Bool).product (a.product (b.product c))

end Decoder.Addresses

end

/-! Dinur/paper/costreuse.tex. The detection bound for the symmetrical
law, handling the opposite physical order by a transposed vector (sec:reuse). -/

namespace Anchors
open Decoder
variable (d : Anchors A T L F)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (P : A → Projectors L ι) (Q : A → Projectors L κ) (u : ι × κ → ℂ)

omit [Fintype A] in
/-- Reversing the address order exchanges the players and transposes the state. -/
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

/-- Apply address rejection and list detection in the original orientation. -/
lemma first_order :
    W.γ*N₂ u ≤ d.α.E fun x => d.β.E fun y => d.p.E fun z =>
      d.anchors.score P Q u (false,x,y,z) := by
  have he := d.common (fun x => P (.inl x)) (fun y => Q (.inr y)) u
  simpa only [Anchors.score,Anchors.missL,Anchors.missR,Anchors.mismatch,anchors,
    Bool.not_false,Bool.false_eq_true,if_false,if_true,Sum.elim_inl,Sum.elim_inr,
    Draw.add,Draw.const] using he

/-- Average both orders to prove the common-vector detection estimate. -/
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

end MIPStar.GapFormal.ScalePrice
