import Connes.GapFormal.RawDecoder

/-! Dinur/paper/costscaleprice.tex. Reduce the terminal estimate
to recovery by ordinary POVMs on the two original local spaces, with
no commuting assumptions on any same-party tests. -/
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

open Enlarge SecantRun
variable [Nonempty D] [Fintype L] [Nonempty L] [Fintype F] [DecidableEq F]
  (c : Claims d D R) (p : a.PointTest c V)
variable {Y U Z H B : Type} [Fintype Y] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq Y] [DecidableEq B]
variable (h : a.PrefixRules c V Y U Z H B)

/-- Enough to construct both local POVMs on any original spaces, using the same POVMs at all
initial, prefix, final and line comparisons (sec:scaleprice). -/
def Recovers : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
    (E : Exposure (a.menu.game V q hq) f.price ι κ),
    ∃ M N, a.Recovery E c p M N

include h
variable (hs : d.Sound) (ha : a.Valid) (hi : a.Initial c V) (hx : a.Passive V)
include hs ha hi hx

/-- Obtain detection by dilating the chosen POVMs once for all comparisons (sec:scaleprice). -/
theorem detect_povm (g : Tuning f) (sep : Signal.Separate S) {M N}
    (u : a.Recovery S c p M N) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) := by
  classical
  obtain ⟨C,hc⟩ := a.centers S ha hx
  obtain ⟨l⟩ := BridgePVM.dilation L ι ι
  obtain ⟨r⟩ := BridgePVM.dilation L κ κ
  choose P hp using fun i => realize l (M i)
  choose Q hq' using fun i => realize r (N i)
  let b := Classical.arbitrary D
  obtain ⟨hm,hu⟩ := a.recovery_pull S c p M N b l r hp hq' (C:=C) u
  exact smaller l r b S
    (a.all_comparisons (bigger l r b S) P Q c p h g (Enlarge.prices l r b S sep)
      hs ha (a.moved_centers S b l r hc) hm hi hu)

/-- Use the recovery guarantee to prove each of the three direct estimates (sec:scaleprice). -/
theorem estimates (u : a.Recovers c p) (i : Fin 3) :
    a.menu.Estimate V (rowSigns i).1.le (fees i).price (rates i) (SecantRun.prices i) := by
  apply Menu.estimate_of_detection _ (fees i).sep
  intro U K _ _ _ _ E sep
  obtain ⟨M,N,hm⟩ := u U K E
  exact a.detect_povm E c p h hs ha hi hx (tuned i) sep hm

/-- sec:scaleprice. Pull recovery back to the initial spaces and apply all three prices to the
same trial. -/
theorem from_recovery_trial (o : a.Rational) (code : Codec widths X D)
    (w : a.menu.Profile code.kind) (cmp : Comparison (a.menu.physical V))
    (mir : Mirrors V) (seen : Visible (a.menu.physical V) code code)
    (u : a.Recovers c p) :
    HasTrial :=
  Menu.from_estimates_trial ha.menu_valid o.odds code w cmp mir seen (fun i => (fees i).price)
    (a.estimates c p h hs ha hi hx u)

/-- Cap the trial from `from_recovery_trial` and count all four messages in sec:scaleprice. -/
theorem from_recovery (o : a.Rational) (code : Codec widths X D)
    (w : a.menu.Profile code.kind) (cmp : Comparison (a.menu.physical V))
    (mir : Mirrors V) (seen : Visible (a.menu.physical V) code code)
    (u : a.Recovers c p) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (from_recovery_trial a c p h hs ha hi hx o code w cmp mir seen u)

end Sampler
#print axioms Sampler.detect_povm
#print axioms Sampler.estimates
#print axioms Sampler.from_recovery_trial
#print axioms Sampler.from_recovery
end MIPStar.GapFormal.ScalePrice
