import Connes.GapFormal.TrialLedger
import Connes.GapFormal.Detection

/-! Dinur/paper/costscaleprice.tex sec:scaleprice, use at the terminal game.
Reduce the three prices to detection on the two different local tariffs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Menu
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {X D ι κ J : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Menu X} {V : X → X → D → D → Bool} {s : X → Style} {q : ℝ}
  {price : J → Penalty} {hq : 0 ≤ q} (S : Exposure (m.game V q hq) price ι κ)
open SecantRun

/-- Required from the local decoder and transcript argument. Neither the inspection price nor a
bound on the conditional success occurs here (sec:scaleprice). -/
def Detects (m : Menu X) (V : X → X → D → D → Bool) (hq : 0 ≤ q)
    (price : J → Penalty) (t : Tariff) : Prop :=
  ∀ (U K : Type) [Fintype U] [Fintype K] [DecidableEq U] [DecidableEq K]
    (S : Exposure (m.game V q hq) price U K), Separate S →
    Nonempty (Detection t (ledger S t) (N₂ (center S)) (spread S))

/-- A detection estimate on each exposure gives the required one-slot vector inequality
(sec:scaleprice). -/
theorem estimate_of_detection (i : Fin 3) (hc : separationPrice ∈ Set.range price)
    (h : m.Detects V (rowSigns i).1.le price (tariff i)) :
    m.Estimate V (rowSigns i).1.le price (rates i) (prices i) := by
  intro U K _ _ _ _ S he
  obtain ⟨d⟩ := h _ _ S he
  obtain ⟨r,h₁,h₂⟩ := reserved i
  rw [h₁,h₂]
  exact (d.bound r).trans (with_independent S r hc)

#print axioms estimate_of_detection
end MIPStar.GapFormal.ScalePrice.Menu
