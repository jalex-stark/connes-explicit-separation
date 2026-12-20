import Connes.GapFormal.FailurePrice
import Connes.GapFormal.RecordResult
import Connes.GapFormal.BatchKey

/-! Dinur/paper/costscaleprice.tex. The exact terminal theorem from
one local trace statement and one independent cubic record game. -/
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

/-- The single-player estimate before instantiating any batch (sec:scaleprice). -/
def LocalTrace : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), TraceBound m

/-- Supply the decoder price from the local trace theorem and a compatible mask family
(sec:scaleprice). -/
theorem trace_price (q : Fintype.card F = 2^18) (h : LocalTrace s)
    (b : Bundle F) (k : Hash.Masks F) (hk : k.Fits b) : Priced s b := by
  intro ι κ _ _ _ _ M N m n v
  exact price v M N m n q (h _ ι M m) (h _ κ N n)
    (averaged_price v M N b s k hk) (design b s q)

variable [Nonempty X] (g : Source X Y I J F)
include g in
/-- sec:scaleprice. Select a batch with suitable masks and apply the local trace estimate. -/
theorem from_trace_trial (n : Sizes X Y F) (h : LocalTrace s) :
    HasTrial := by
  obtain ⟨b,k,hk⟩ := Hash.exists_bundle n.field
  exact from_source_trial g n s b (recovery s b n.field (trace_price s n.field h b k hk))

include g in
/-- Cap the trial from `from_trace_trial` and count all four messages in sec:scaleprice. -/
theorem from_trace (n : Sizes X Y F) (h : LocalTrace s) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (from_trace_trial s g n h)

#print axioms trace_price
#print axioms from_trace_trial
#print axioms from_trace
end MIPStar.GapFormal.ScalePrice.Codes
