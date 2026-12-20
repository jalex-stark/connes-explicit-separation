import Connes.GapFormal.LineLabels
import Connes.GapFormal.WireResult
import Connes.GapFormal.LocalRecovery

/-! Dinur/paper/costpacked.tex. The inputs needed from the first
power and its record construction. Both discrepancies use the complete
records, even if an address has probability zero. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]

/-- The seven discrepancy rows of the independent-address game (sec:packed). -/
structure Source (X Y I J F : Type) [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Field F] [Fintype F] [DecidableEq F] where
  G : Game X Y I J
  α : Draw X
  β : Draw Y
  oddsX : FiniteOdds α
  oddsY : FiniteOdds β
  nz : G.total ≠ 0
  gap : G.qValue ≤ 1-975/1000
  free : ∀ x y, G.μ x y = α.w x*β.w y
  readX : X → Record F → I
  readY : Y → Record F → J
  A : X → Y → Record F → Rows F
  B : X → Y → Record F → Rows F
  ca : ∀ x y i, Cubic (fun v => A x y v i)
  cb : ∀ x y i, Cubic (fun v => B x y v i)
  loss : ∀ x y u v, reject G x y (readX x u) (readY y v) → A x y u ≠ B x y v
  perfect : Mirrors (fun x y u v => decide (A x y u = B x y v))


namespace Source
variable (g : Source X Y I J F) (s : Fin 18 ↪ F) (E : Fin 15 ↪ F) (p : Cell ↪ Grid)
    (m : Weight → Rows F →ₗ[F] F)
    (hm : HS.Collision (Draw.uniform Weight) (fun i v => m i v) (2/262144))

/-- Use both address laws and a linear discrepancy weight to form reversible anchors
(sec:packed). -/
def addresses : Decoder.Addresses X Y (Outcome F) (Outcome F) I J Weight F where
  G := g.G
  α := g.α
  β := g.β
  p := Draw.uniform Weight
  nonzero := g.nz
  gap := g.gap
  free := g.free
  readX x a := g.readX x (record s E p a)
  readY y b := g.readY y (record s E p b)
  f x y k a := m k (g.A x y (record s E p a))
  g x y k b := m k (g.B x y (record s E p b))
  s := ok
  t := ok
  detect x y _ _ h _ _ := hm _ _ (g.loss x y _ _ h)

/-- The address and weight sampler has rational probabilities (sec:packed). -/
theorem rational :
    FiniteOdds (g.addresses s E p m hm).anchors.sample :=
  (g.addresses s E p m hm).rational g.oddsX g.oddsY (FiniteOdds.uniform _)

/-- Lift the source mirrors to correct label predictions on the chosen information set
(sec:packed). -/
theorem complete (cp : Capacity s E p) : ∃ (Z D : Type) (_ : Fintype D) (S : Synchronous Z D)
    (q : Site X Y → Z) (l : Site X Y → D → Outcome F),
    Protocol.Accurate (g.addresses s E p m hm) S q l := by
  obtain ⟨Z,D,hD,S,u,v,a,b,h⟩ := g.perfect
  choose code encode using cp
  refine ⟨Z,D,hD,S,Sum.elim u v,Sum.elim (fun x i => some (code (a x i)))
    (fun y j => some (code (b y j))),?_⟩
  intro x y i j hij k
  have e := of_decide_eq_true (h x y i j hij)
  simp only [addresses,Sum.elim_inl,Sum.elim_inr,encode,e]

end Source
#print axioms Source.addresses
#print axioms Source.rational
#print axioms Source.complete
end MIPStar.GapFormal.ScalePrice.Codes
