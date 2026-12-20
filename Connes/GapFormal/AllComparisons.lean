import Connes.GapFormal.ExamBound
import Connes.GapFormal.ExamPrice
import Connes.GapFormal.ExamCutoff

/-! Dinur/paper/costdirect.tex, eq:Efull and eq:twosquare. The full
direct estimate on the physical sampler from two decoder costs. -/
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

open Stack
variable (p : a.PointTest c V)

variable {C : A → ι × κ → ℂ}

/-- Pay the final path error by the square of the last-claim bound (eq:Efull). -/
theorem last_claim (g : Tuning f) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (hu : a.Cutoff S P Q c p) :
    (a.paths S P Q c).finalMass ≤ ((Menu.ledger S t).last t)^2 := by
  rw [← a.terminal_eq S P Q c]
  exact g.last_mean _ a.exam (Lp:=E₂ (fair a.menu.P) (Signal.loss S))
    (Dp:=E₂ (fair a.menu.P) S.D) (La:=E₂ (fair a.menu.A) (Signal.loss S))
    (Da:=E₂ (fair a.menu.A) S.D)
    (Draw.nn _ fun _ => event_nn _ _ _ _) (Draw.nn _ fun _ => S.nonneg _ _)
    (Draw.nn _ fun _ => event_nn _ _ _ _) (Draw.nn _ fun _ => S.nonneg _ _)
    rfl rfl (a.terminal_nn S P Q c) (a.terms_nn S P Q c p)
    (a.first_price S P Q c p ha hc hp hu) (a.second_price S c p ha)
    (a.shift_price S ha) (a.fourth_price S c p) (a.fifth_price S)
    (a.terminal_bound S P Q c p)

variable {M U Z H B : Type} [Fintype M] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq M] [DecidableEq B]
/-- All three events use the same normalized trial law (eq:Efull). -/
theorem all_comparisons (h : a.PrefixRules c V M U Z H B) (g : Tuning f)
    (sep : Signal.Separate S) (hs : d.Sound) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (hi : a.Initial c V) (hu : a.Cutoff S P Q c p) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) :=
  a.from_last S P Q c h g sep hs ha hc hp hi (a.last_claim S P Q c p g ha hc hp hu)

end Sampler
#print axioms Sampler.last_claim
#print axioms Sampler.all_comparisons
end MIPStar.GapFormal.ScalePrice
