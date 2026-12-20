import Connes.GapFormal.ThreeOrigins

/-! Dinur/paper/costprices.tex test B. The address on the decoder side
is selected before the hidden weight index. The involution swaps the two
address roles while preserving their weights. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype A] [Fintype T] [Fintype L]
  [Fintype F] [DecidableEq F] [Fintype X] [Fintype D] [Fintype R]


/-- T contains both old addresses, their order, and the weight seed. A is one address with its
type. The label L includes a failure outcome (sec:prices). -/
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

/-- Left failure projection for the selected address (sec:prices). -/
def missL (z : T) := Decoder.failL (κ:=κ) (P (d.addr z)) (d.ok (d.addr z))
/-- Right failure projection for the selected address (sec:prices). -/
def missR (z : T) := Decoder.failR (ι:=ι) (Q (d.addr z)) (d.ok (d.addr z))

/-- Disagreement of successful initial predictions at opposite addresses (sec:prices). -/
def mismatch (z : T) := Stack.mismatch (P (d.addr z)) (Q (d.addr (d.back z)))
  (d.ok (d.addr z)) (d.ok (d.addr (d.back z))) (d.start z) (d.start (d.back z))

/-- Sum of both failure energies and the successful disagreement energy (sec:prices). -/
def score (u : ι × κ → ℂ) (z : T) :=
  N₂ (d.missL P z *ᵥ u)+N₂ (d.missR Q (d.back z) *ᵥ u)+N₂ (d.mismatch P Q z *ᵥ u)

/-- Lower bound evaluated at an arbitrary common vector before the challenges are sampled
(sec:prices). -/
def Sound : Prop :=
  ∀ (I K : Type) [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (M : A → Projectors L I) (N : A → Projectors L K) (u : I × K → ℂ),
    W.γ*N₂ u ≤ d.sample.E (d.score M N u)

end Anchors

/-- Uniform coin for the physical ordering (sec:prices). -/
def coin := Draw.uniform Bool

/-- Compute a fair coin expectation by averaging its two outcomes (sec:prices). -/
lemma coin_E (f : Bool → ℝ) : coin.E f = (f false+f true)/2 := by
  simp only [coin,Draw.uniform,Draw.E,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

namespace Decoder.Addresses
variable {Y I J Z : Type} [Fintype Y] [Fintype I] [Fintype J] [Fintype Z]
  (d : Addresses X Y L L I J Z F)

/-- Sample an orientation, both addresses and the common weight index (sec:prices). -/
def order : Draw (Bool × X × Y × Z) := coin.product (d.α.product (d.β.product d.p))

omit [Fintype L] [Fintype F] in
/-- Expand the order average over the two placements of the players (sec:prices). -/
lemma order_E (v : Bool × X × Y × Z → ℝ) :
    d.order.E v = (d.α.E (fun x => d.β.E fun y => d.p.E fun z => v (false,x,y,z))+
      d.α.E (fun x => d.β.E fun y => d.p.E fun z => v (true,x,y,z)))/2 := by
  simp only [order,Draw.product_E,coin_E]

/-- Turn the independent addresses and shared weight into reversible comparison prompts
(sec:prices). -/
def anchors : Anchors (X ⊕ Y) (Bool × X × Y × Z) L F where
  sample := d.order
  back i := (!i.1,i.2)
  addr i := if i.1 then .inr i.2.2.1 else .inl i.2.1
  ok := Sum.elim (fun _ => d.s) (fun _ => d.t)
  start i := if i.1 then d.g i.2.1 i.2.2.1 i.2.2.2 else d.f i.2.1 i.2.2.1 i.2.2.2
  twice i := by simp
  symm v := by rw [order_E,order_E,add_comm]; rfl

omit [Fintype L] [Fintype F] in
/-- Rational component laws give rational probabilities for the comparison prompts (sec:prices). -/
theorem rational (a : FiniteOdds d.α) (b : FiniteOdds d.β) (c : FiniteOdds d.p) :
    FiniteOdds d.anchors.sample :=
  (FiniteOdds.uniform Bool).product (a.product (b.product c))

end Decoder.Addresses
#print axioms Decoder.Addresses.anchors
#print axioms Decoder.Addresses.rational
end MIPStar.GapFormal.ScalePrice
