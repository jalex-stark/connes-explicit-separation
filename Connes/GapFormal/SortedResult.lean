import Connes.GapFormal.HarmonicPrice

/-! costscaleprice.tex. Reduction to sorted scoring and construction of the cubic source. -/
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

open Grove Channel
variable [CharP F 2] (s : Fin 18 ↪ F)

/-- Point-decoding estimate at every trace-one insertion (sec:scaleprice). -/
def LocalScore : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), Flow.Scored m

/-- Apply the harmonic block estimate to reduce the static inequality to the sorted score
(sec:scaleprice). -/
theorem score_static (q : Fintype.card F = 2^18) (h : LocalScore s) : LocalStatic s := by
  intro b ι _ _ M m
  exact Flow.static_from_tests m (h b ι M m)
    (Harmonic.price _ _ M rfl (rare s b q) q)

variable [Nonempty X] (g : Source X Y I J F)
include g in
/-- sec:scaleprice. Pay for the sorted score using the whole and separated harmonic tests. -/
theorem from_score_trial (n : Sizes X Y F) (h : LocalScore s) :
    HasTrial :=
  from_static_trial s g n (score_static s n.field h)

include g in
/-- Cap the trial from `from_score_trial` and count all four messages in sec:scaleprice. -/
theorem from_score (n : Sizes X Y F) (h : LocalScore s) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (from_score_trial s g n h)

#print axioms score_static
#print axioms from_score_trial
#print axioms from_score
end MIPStar.GapFormal.ScalePrice.Codes
