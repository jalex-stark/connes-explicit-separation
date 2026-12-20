import Connes.GapFormal.SamplerBill

/-! Dinur/paper/costmoving.tex eq:mixroot and costdirect.tex. One
displaced center per address for both orientations and all local tests. -/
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
/-- Data used by the decoder failure and the two costs of movement (eq:mixroot). -/
structure Centers (C : A → ι × κ → ℂ) : Prop where
  joint : ∀ i, (a.atAddr i).jointCost S (C i) ≤ t.T*(a.atAddr i).totalBill S
  move : ∀ i, N₂ ((a.atAddr i).mid S-C i) ≤ t.c*(a.atAddr i).varAt S
  line : ∀ i, N₂ ((a.atAddr i).lineMid S-C i) ≤
    W.centerDrift t^2*(t.T*(a.atAddr i).totalBill S)

/-- Choose one feasible displaced center per address (eq:mixroot). -/
theorem centers (ha : a.Valid) (hi : a.Passive V) : ∃ C, a.Centers S C := by
  choose C he hm hl using fun i => (ha.localLaw i).centers S (a.pilot_loss S hi i)
  exact ⟨C,he,hm,hl⟩

/-- Pure line midpoint at an anchor (eq:mixroot). -/
def pure (z : T) := (a.loc z).lineMid S

/-- Bound average midpoint variation by the physical line charge (eq:mixroot). -/
lemma pure_variance (ha : a.Valid) :
    d.sample.E (fun z => (a.loc z).line.variation (a.loc z).line S.u S.v (a.pure S z)) ≤
    628/1000/(1-W.s₀)*E₂ (fair a.menu.P) S.D := by
  rw [E₂,ha.line,← d.sample.scale]
  exact d.sample.mono fun z => (ha.loc z).line_spread S

variable {C : A → ι × κ → ℂ}

/-- Transfer from the pure line center to the selected mixed center on average (eq:mixroot). -/
theorem from_pure (ha : a.Valid) (hc : a.Centers S C) :
    √(d.sample.E (fun z => N₂ (a.pure S z-C (d.addr z)))) ≤
    W.centerDrift t*(Menu.ledger S t).radius (t:=t) := by
  have e := d.sample.mono fun z => hc.line (d.addr z)
  rw [d.sample.scale,d.sample.scale] at e
  have hv : 0 ≤ W.centerDrift t := sqrt_nonneg _
  rw [Ledger.radius,← a.integrated S ha,← sqrt_sq hv,← sqrt_mul (sq_nonneg _)]
  exact sqrt_le_sqrt e

variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)

/-- Mean failure energy of the two local decoder placements (eq:mixroot). -/
def failureAt (d : Anchors A T L F) (i : A) (u : ι × κ → ℂ) :=
  (N₂ (Decoder.failL (P i) (d.ok i) *ᵥ u)+N₂ (Decoder.failR (Q i) (d.ok i) *ᵥ u))/2

/-- The first inequality of eq:target with measured loss instead of
twice the mean loss. The factor two is already in wp and wj. -/
def DecoderLoss (C : A → ι × κ → ℂ) :=
  ∀ i, failureAt P Q d i (C i) ≤ (a.atAddr i).jointCost S (C i)

/-- Charge both decoder placements on average to the measured mixture (eq:mixroot). -/
theorem failure_price (ha : a.Valid) (hc : a.Centers S C) (hp : a.DecoderLoss S P Q C) :
    d.sample.E (fun z => failureAt P Q d (d.addr z) (C (d.addr z))) ≤
    t.T*(Menu.ledger S t).mixed := by
  rw [← a.integrated S ha,← d.sample.scale]
  exact d.sample.mono fun z => (hp _).trans (hc.joint _)

end Sampler
#print axioms Sampler.centers
#print axioms Sampler.from_pure
#print axioms Sampler.failure_price
end MIPStar.GapFormal.ScalePrice
