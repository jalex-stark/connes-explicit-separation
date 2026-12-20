import Connes.GapFormal.HiddenStage
import Connes.GapFormal.InitialCross

/-! Dinur/paper/costdirect.tex eq:Efull. Integrate the packed prefix
tests and close the transcript conditional on the final point test. -/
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

open Real
variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)
variable [Fintype F] [DecidableEq F] (c : Claims d D R)

variable {M U Z H B : Type} [Fintype M] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq M] [DecidableEq B]
variable (h : a.PrefixRules c V M U Z H B)

omit [Fintype D] [Fintype B] [Fintype M] [DecidableEq M] [Fintype L] [Fintype F] [Nonempty X] in
include h in
/-- Average each conditional stage estimate over the full transcript law (eq:Efull). -/
theorem price_law (x y b : T → R → ℝ) (k : ℝ) (j : Fin 18)
    (g : ∀ i u, StageBound k
      ((h.future.product h.key).E fun z => x i (h.join j u z))
      ((h.future.product h.key).E fun z => y i (h.join j u z))
      ((h.future.product h.key).E fun z => b i (h.join j u z))) :
    StageBound k (a.tape.E fun z => x z.1 z.2) (a.tape.E fun z => y z.1 z.2)
      (a.tape.E fun z => b z.1 z.2) := by
  simp only [tape,Draw.product_E]
  refine StageBound.mean d.sample fun i => ?_
  rw [← h.law j (x i),← h.law j (y i),← h.law j (b i)]
  exact StageBound.mean h.past (g i)

/-- Mean payment at a fixed prefix in the two physical placements (eq:Efull). -/
def inspection (j : Fin 18) :=
  (a.tape.E (fun z => a.billL S z.1 z.2 j)+a.tape.E (fun z => a.billR S z.1 z.2 j))/2

omit [Fintype L] [Fintype F] [DecidableEq F] in
/-- Uniform stage averaging recovers the C entry of the ledger (eq:Efull). -/
lemma inspections : stages.E (a.inspection S) = (Menu.ledger S t).C := by
  rw [← a.stage_fee S,fair_E]
  change _ = (a.inspectStage.E _ + a.inspectStage.E _)/2
  unfold inspection
  simp only [inspectStage,Draw.map_E,Draw.product_E,div_eq_mul_inv,
    Draw.scale',Draw.add]
  rw [stages.flip a.tape,stages.flip a.tape]
  rfl

include h
/-- Pay for one correction using the corresponding incoming error and inspection charge
(eq:Efull). -/
theorem paid_stage (sep : Signal.Separate S) (j : Fin 18) :
    StageBound f.TK (a.inspection S j) ((a.paths S P Q c).bad j.castSucc)
      ((a.paths S P Q c).edge j) := by
  rw [path_bad,path_edge]
  exact StageBound.half
    (a.price_law c h (fun i r => a.billL S i r j)
      (fun i r => (a.trackL S Q c i r).bad j.castSucc)
      (fun i r => (a.trackL S Q c i r).edge j) f.TK j
      (fun i u => a.hiddenL S Q c h sep i j u))
    (a.price_law c h (fun i r => a.billR S i r j)
      (fun i r => (a.trackR S P c i r).bad j.castSucc)
      (fun i r => (a.trackR S P c i r).edge j) f.TK j
      (fun i u => a.hiddenR S P c h sep i j u))

/-- Sum the stage payments to control the entire trajectory (eq:Efull). -/
theorem full_transcript (g : Tuning f) (sep : Signal.Separate S)
    (hl : (a.paths S P Q c).finalMass ≤ ((Menu.ledger S t).last t)^2) :
    (Menu.ledger S t).Transcript t (a.paths S P Q c).radius (√(a.paths S P Q c).edges) :=
  (a.paths S P Q c).transcript g _ stages (a.inspection S)
    (fun j => (a.paths S P Q c).bad j.castSucc) (a.paths S P Q c).edge
    (fun j => (a.paid_stage S P Q c h sep j).xn) (fun j => (a.paths S P Q c).bad_nn j.castSucc)
    (a.inspections S) rfl rfl hl (fun j => (a.paid_stage S P Q c h sep j).price)

/-- Combine a last-claim bound with transcript and decoder prices to obtain detection (eq:Efull). -/
theorem from_last {C : A → ι × κ → ℂ} (g : Tuning f) (sep : Signal.Separate S)
    (hs : d.Sound) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (hi : a.Initial c V)
    (hl : (a.paths S P Q c).finalMass ≤ ((Menu.ledger S t).last t)^2) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) :=
  a.detect S P Q hs ha hc hp (a.full_transcript S P Q c h g sep hl) (a.success_bar S P Q c hi)

end Sampler
#print axioms Sampler.inspections
#print axioms Sampler.paid_stage
#print axioms Sampler.full_transcript
#print axioms Sampler.from_last
end MIPStar.GapFormal.ScalePrice
