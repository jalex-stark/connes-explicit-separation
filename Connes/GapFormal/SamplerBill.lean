import Connes.GapFormal.SamplerLaws

/-! Dinur/paper/costdirect.tex eq:directS, integrating local bills at
their exact conditional and physical laws. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler
variable (a : Sampler d X R)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)


/-- No compatibility rule rejects two batch prompts (eq:directS). -/
def Passive (a : Sampler d X R) (V : X → X → D → D → Bool) : Prop :=
  ∀ i x y, (a.atAddr i).batch.w x ≠ 0 → (a.atAddr i).batch.w y ≠ 0 →
    ∀ b c, V x y b c = true

/-- The passive batch pilot incurs no rejection loss (eq:directS). -/
lemma pilot_loss (h : a.Passive V) (i : A) :
    E₂ (a.atAddr i).I (Signal.loss S) = 0 := by
  rw [E₂,LocalTests.I,Draw.product_E]
  let p := (a.atAddr i).batch
  change p.E (fun x => p.E fun y => Signal.loss S x y) = _
  rw [Draw.E]
  refine sum_eq_zero fun x _ => ?_
  by_cases he : p.w x = 0
  · rw [he,zero_mul]
  rw [Draw.E]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
  by_cases hf : p.w y = 0
  · rw [hf,zero_mul]
  change p.w y*event _ _ _ (fun b c => !(V x y b c)) = 0
  simp only [event,h _ _ _ he hf,Bool.not_true,Bool.false_eq_true,if_false,
    sum_const_zero,mul_zero]

/-- The average local price is exactly the measured mixed price (eq:directS). -/
lemma integrated (ha : a.Valid) :
    d.sample.E (fun z => (a.loc z).totalBill S) = (Menu.ledger S t).mixed := by
  simp only [Ledger.mixed,Ledger.rest,Menu.ledger,Menu.tested,
    LocalTests.totalBill,LocalTests.billed,E₂,ha.line,a.batch,a.pilot,
    d.sample.add,d.sample.scale]
  ring

/-- Integrate the line-only price under the physical two-line law (eq:directS). -/
lemma pure_fee (ha : a.Valid) :
    d.sample.E (fun z => (a.loc z).lineBill S) =
    (1+1/(f.tp-1))*E₂ (fair a.menu.P) (Signal.loss S)+f.TP*E₂ (fair a.menu.P) S.D := by
  simp only [LocalTests.lineBill,E₂,ha.line,d.sample.add,d.sample.scale]

/-- The two-continuation cost equals the cross entry of the ledger (eq:directS). -/
lemma cross_fee :
    a.two.E (fun z => HS.stageBill f S (a.crossPair z).1 (a.crossPair z).2) =
      (Menu.ledger S t).B := by
  simp only [HS.stageBill,Menu.ledger,Menu.tested,E₂,a.same_cross,a.two.add,a.two.scale]

/-- A uniform stage comparison costs the prefix entry of the ledger (eq:directS). -/
lemma stage_fee :
    (fair a.menu.C).E (fun z => HS.stageBill f S z.1 z.2) = (Menu.ledger S t).C := by
  simp only [HS.stageBill,Menu.ledger,Menu.tested,E₂,Draw.add,Draw.scale]

end Sampler
#print axioms Sampler.pilot_loss
#print axioms Sampler.integrated
#print axioms Sampler.cross_fee
#print axioms Sampler.stage_fee
end MIPStar.GapFormal.ScalePrice
