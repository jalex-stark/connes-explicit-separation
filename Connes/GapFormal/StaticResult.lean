import Connes.GapFormal.PromptIncidence

/-! costscaleprice.tex. The entire joint cost holds for the verifier.
Only the static retained-penalty estimate and cubic source remain. -/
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

omit [CharP F 2] in
/-- The actual scalar readings satisfy the required collision dichotomy (sec:scaleprice). -/
lemma rare (b : Bundle F) (q : Fintype.card F = 2^18) :
    Prompt.Rare (chart s) (b.geometry s) := by
  intro w
  have l (t : F) (x : Word F) :
      (b.geometry s).scalar (point (chart s) w t) x = evalAt (n:=14) t x := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  intro x y k
  simpa only [l,q,Nat.cast_pow,Nat.cast_ofNat,Grove.h,
    show (2:ℝ)^18 = 262144 by norm_num] using (Wire.collision 14 x y k)

/-- The joint estimate holds for the verifier's line measurement (sec:scaleprice). -/
theorem joint (b : Bundle F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Instruments F ι) (q : Fintype.card F = 2^18) :
    Ramp.Joint (scan (b.geometry s) M) :=
  Prompt.joint _ _ M rfl (rare s b q) q

/-- The retained-penalty bound at a single arbitrary matrix contraction (sec:scaleprice). -/
def LocalStatic : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)),
      Ramp.Static (scan (b.geometry s) M) (chargeOp m)

/-- Reduce the local trace estimate to the static comparison (sec:scaleprice). -/
theorem static_trace (q : Fintype.card F = 2^18) (h : LocalStatic s) : LocalTrace s := by
  intro b ι _ _ M m
  exact Ramp.from_joint _ m (h b ι M m) (joint s b M q)

variable [Nonempty X] (g : Source X Y I J F)
include g in
/-- sec:scaleprice. Integrate the retained penalty before constructing the trial. -/
theorem from_static_trial (n : Sizes X Y F) (h : LocalStatic s) :
    HasTrial :=
  from_trace_trial s g n (static_trace s n.field h)

include g in
/-- Cap the trial from `from_static_trial` and count all four messages in sec:scaleprice. -/
theorem from_static (n : Sizes X Y F) (h : LocalStatic s) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 :=
  HasTrial.pack (from_static_trial s g n h)

#print axioms joint
#print axioms from_static_trial
#print axioms from_static
end MIPStar.GapFormal.ScalePrice.Codes
