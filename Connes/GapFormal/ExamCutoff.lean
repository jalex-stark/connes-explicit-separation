import Connes.GapFormal.LineMeeting
import Connes.GapFormal.PureFailure

/-! Dinur/paper/costdirect.tex. Integrate eq:cutoff of costdecode.tex
at the ordinary line midpoint. This is the only decoder input used
for the final endpoint beyond the failure estimate. -/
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

/-- Average decoder and auxiliary line disagreement at one address and vector (eq:cutoff). -/
def extraAt (i : T) (u : ι × κ → ℂ) :=
  a.data.E fun r => (a.through i r).E fun y =>
    (a.extraR S Q c p i r y u+a.extraL S P c p i r y u)/2

/-- The local auxiliary disagreement is nonnegative (eq:cutoff). -/
lemma extra_pos (i) (u) : 0 ≤ a.extraAt S P Q c p i u :=
  a.data.nn fun r => (a.through i r).nn fun y =>
    div_nonneg (add_nonneg (sq_nonnegative _) (sq_nonnegative _)) (by norm_num)

/-- Rewrite the auxiliary experiment as an address average at the pure midpoint (eq:cutoff). -/
lemma extra_eq :
    a.exam.E (a.auxiliary S P Q c p) =
    d.sample.E fun i => a.extraAt S P Q c p i (a.pure S i) :=
  a.by_extra (fun i r y => a.extraR S Q c p i r y (a.pure S i))
    (fun i r y => a.extraL S P c p i r y (a.pure S i))

/-- Decoder cutoff on the coarsened endpoint. The P loss upper bounds scalar disagreement on any
vector (eq:cutoff). -/
def Cutoff := ∀ i, let u := a.pure S i;
  (1-W.cutoff)*√(a.extraAt S P Q c p i u) ≤
  √2*W.lineCut*√((a.loc i).pointCost S u)+W.cutoff*√(failureAt P Q d (d.addr i) u)

/-- Integrate the decoder cutoff inequality at the ordinary line midpoint (eq:cutoff). -/
theorem cutoff_lift (h : a.Cutoff S P Q c p) :
    (1-W.cutoff)*√(a.exam.E (a.auxiliary S P Q c p)) ≤
    √2*W.lineCut*√(d.sample.E fun i => (a.loc i).pointCost S (a.pure S i))+
      W.cutoff*√(d.sample.E fun i => failureAt P Q d (d.addr i) (a.pure S i)) := by
  let x := fun i => a.extraAt S P Q c p i (a.pure S i)
  let y := fun i => (a.loc i).pointCost S (a.pure S i)
  let z := fun i => failureAt P Q d (d.addr i) (a.pure S i)
  have hv : 0 ≤ √2*W.lineCut := by unfold W.lineCut; positivity
  have hz := W.cutoff_range.1.le
  have hx := sub_nonneg.mpr W.cutoff_range.2.le
  have e := d.sample.rms_le (f:=fun i => (1-W.cutoff)*√(x i))
    (g:=fun i => √2*W.lineCut*√(y i)+W.cutoff*√(z i)) (fun i => by
      rw [abs_of_nonneg (mul_nonneg hx (sqrt_nonneg _))]
      exact h i)
  have e' := e.trans (d.sample.rms_add (fun i => √2*W.lineCut*√(y i))
    (fun i => W.cutoff*√(z i)))
  rw [d.sample.rms_scale hx,d.sample.rms_scale hv,d.sample.rms_scale hz,
    d.sample.rms_root (f:=x) (fun _ => extra_pos ..),
    d.sample.rms_root (f:=y) (fun _ => Draw.nn _ (fun _ => event_nn _ _ _ _)),
    d.sample.rms_root (f:=z) (fun _ => fail_pos ..)] at e'
  rw [a.extra_eq S P Q c p]
  exact e'

/-- Price the first endpoint term by line loss and the mixed radius (eq:cutoff). -/
theorem first_price {C : A → ι × κ → ℂ} (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (h : a.Cutoff S P Q c p) :
    (1-W.cutoff)*√(a.exam.E (a.auxiliary S P Q c p)) ≤
    √2*W.lineCut*√((1+1/(f.tp-1))*E₂ (fair a.menu.P) (Signal.loss S)+
      f.TP*E₂ (fair a.menu.P) S.D)+
      W.cutoff*((1+W.centerDrift t)*(Menu.ledger S t).radius (t:=t)) := by
  rw [← a.pure_fee S ha]
  exact (a.cutoff_lift S P Q c p h).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (d.sample.mono fun i => (ha.loc i).pure S))
      (by unfold W.lineCut; positivity))
    (mul_le_mul_of_nonneg_left (a.pure_failure S P Q ha hc hp) W.cutoff_range.1.le))

end Sampler
#print axioms Sampler.extra_eq
#print axioms Sampler.cutoff_lift
#print axioms Sampler.first_price
end MIPStar.GapFormal.ScalePrice
