import Connes.HalfGap.Base
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.CorrectLegal
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Corner
import Connes.HalfGap.Game.Covered
import Connes.HalfGap.Game.Crossing
import Connes.HalfGap.Game.Factors
import Connes.HalfGap.Game.Gate
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.LoomSite
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.PairedLine
import Connes.HalfGap.Game.Prices
import Connes.HalfGap.Game.ProjectedFees
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Six
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Tariff
import Connes.HalfGap.Game.TestCloud
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Game.Together
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Average the two projected estimates to recover the final comparison. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open HalfGap.Grove ScalePrice.Decoder HalfGap.Paired
open Connes.Dinur.BridgeWalsh
open ScalePrice.Grove (flip_pair)
variable {A : Type} [Fintype A] {c : Curve.Chart F}
  (a : e.Ledger (Option A)) (j : Pair (Addr W))
local notation "D" => e.shape
local notation "pos₀" => front j
local notation "x₀" => line (pos₀)
local notation "M₁" => lineP S (pos₀)
local notation "M₂" => lineQ S (pos₀)
local notation "S₁" => scan D (M₁)
local notation "S₂" => scan D (M₂)
local notation "f₀" => fun u => a.reading (some u)
local notation "m₀" => lineMid S (pos₀)
local notation "P₁" => (fun w => S.P (x₀ w))
local notation "Q₁" => (fun w => S.Q (x₀ w))
local notation "fullR" => (fun z => S.Q (full j z))
local notation "fullL" => (fun z => S.P (full j z))
local notation "U₁" => (fun w => S.u (x₀ w))
local notation "V₁" => (fun w => S.v (x₀ w))
local notation "U₂" => (fun w => reverse (S.u (x₀ w)))
local notation "V₂" => (fun w => reverse (S.v (x₀ w)))
local notation "W₁" => (fun z => S.v (full j z))
local notation "W₂" => (fun z => reverse (S.u (full j z)))
variable (m : Player (scan e.shape (lineP S (front j))) (fun u => a.reading (some u)))
  (o : Player (scan e.shape (lineQ S (front j))) (fun u => a.reading (some u)))
open Settlement
local notation "R₀" => rightSide S a j m
local notation "L₀" => leftSide S a j o
open ScalePrice (coin_E)
local notation "coin" => ScalePrice.coin

def pooled : Bool → Settlement.Side
  | false => R₀
  | true => L₀

lemma pool_equal (ok : a.ok = Option.isSome) (h : Design c D (f₀)) :
    Settlement.Side.mean coin (pooled S a j m o) =
      record S a j m.measurement o.measurement (((R₀).tested+(L₀).tested)/2)
        (err₂ (m₀) m o) := by
  have t : (R₀).finalLoss = lastR S a j m.measurement := rfl
  have u : (L₀).finalLoss = lastL S a j o.measurement := rfl
  have g : (R₀).failure = pair (m₀) m.failure 1 := rfl
  have l : (L₀).failure = pair (m₀) 1 o.failure := flip_pair (m₀) _ _
  have r : (R₀).wrong = badPred (m₀) m (S₂) := rfl
  have s : (L₀).wrong = badPred (reverse (m₀)) o (S₁) := rfl
  simp only [Settlement.Side.mean,coin_E,pooled,record,t,u,g,l,r,s,right_primary,left_primary,
    right_motion,left_motion,right_observed,left_observed,right_variance S a j m h,
    left_variance S a j o h,right_spread_eq S a j m h,left_spread_eq S a j o h,
    caught,traveled,ok,actual_fail,fail₂,err₂,Settlement.Side.mk.injEq]
  simp only [add_comm (lastR _ _ _ _),add_comm (lightV _ _),and_true,true_and]
  ring

lemma pool_good [CharP F 2] (size : Fintype.card F = 2^18)
    (ok : a.ok = Option.isSome) (h : Design c D (f₀)) :
    (Settlement.Side.mean coin (pooled S a j m o)).Good := by
  apply Settlement.Side.aggregate
  intro z
  cases z
  · exact Grove.clear h (P₁) (fullR) (M₂) m (U₁) (V₁) (W₁) (m₀) (endpoint a j)
      size (fun _ => S.fix_v _) (end_detect a j ok)
  · refine Grove.clear h (Q₁) (fullL) (M₁) o (V₂) (U₂) (W₂) (reverse (m₀)) (endpoint a j)
      size ?_ (end_detect a j ok)
    intro z
    change (1 ⊗ₖ (S.P (full j z)).cut) *ᵥ reverse (S.u (full j z)) = _
    rw [tensor_symm,S.fix_u]

theorem firth [CharP F 2] (size : Fintype.card F = 2^18)
    (ok : a.ok = Option.isSome) (h : Design c D (f₀)) (i : Addr W)
    (m : Player (scan D (lineP S i)) (f₀)) (o : Player (scan D (lineQ S i)) (f₀)) :
    Compared S a i m o := by
  intro j e
  subst i
  have p := pool_good S a j m o size ok h
  rw [pool_equal S a j m o ok h] at p
  exact ⟨_,p⟩

theorem recover [CharP F 2] (size : Fintype.card F = 2^18)
    (ok : a.ok = Option.isSome) (h : Design c D (f₀))
    (pay : ∀ i (m : Player (scan D (lineP S i)) (f₀))
      (o : Player (scan D (lineQ S i)) (f₀)), Affordable S a i m o) :
    Supplies S a :=
  supply S a size ok h pay (firth S a size ok h)

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! Use the same weighted 29-bit list and 9-bit key as in the original batch test. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open ScalePrice.Decoder ScalePrice.Enlarge Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (Point F))
variable [Field F] [DecidableEq F]
open HalfGap.Curve HalfGap.SumTest

def kit (b : ScalePrice.Codes.Bundle F) : BatchKit F := ⟨b.slots,b.law,b.rational,b.hash⟩

def strike (S : Scan F ι) (R : Scan F κ) (u : ι × κ → ℂ) :=
  (Pts).E fun z => N₂ u - ∑ a, pair u ((S.M z).E a) ((R.M z).E a)

abbrev DigestView (F ι : Type) [Fintype ι] [DecidableEq ι] :=
  Batch F → Projectors Digest ι

def reportLoss (b : ScalePrice.Codes.Bundle F) (S : Scan F ι) (Q : DigestView F κ)
    (u : ι × κ → ℂ) :=
  (bunch F b.law).E fun t => (Draw.uniform (Fin 12)).E fun i =>
    let z := member b.slots t i
    (S.lines z).E fun w =>
      event u (S.P z w) (Q t) (fun a d => decide (b.hash t.2.2 i a ≠ d i))

/-- The local geometry of the game for a fixed direction chart. -/
def ground (s : Fin 17 ↪ F) : Geometry F :=
  ⟨Curve.through (Codes.chart s),fun z a => Codes.scalar s z a.1⟩

/-- The local estimate for one geometry and label family, free of all other prompts. -/
def Spending (b : ScalePrice.Codes.Bundle F) {A : Type} [Fintype A] (e : Geometry F)
    (f : A → Point F → F) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (M : Instruments F ι) (N : Instruments F κ)
      (P : DigestView F ι) (Q : DigestView F κ)
      (m : Player (scan e M) f) (n : Player (scan e N) f) (v : ι × κ → ℂ),
    fail₂ v m n ≤ HalfGap.W.wp*strike (scan e M) (scan e N) v+
      HalfGap.W.wj*((reportLoss b (scan e M) Q v+reportLoss b (scan e N) P (reverse v))/2)

end MIPStar.GapFormal.HalfGap.Grove
end

/-! The proved decoder price in dimension 17, transported to the local
estimate required by the HalfGap game. The two developments use the same labels, charts and
fallback 1/2, and differ only in the alphabet of a line reply. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
open ScalePrice.Decoder ScalePrice.Enlarge
variable {F ι κ : Type} [Fintype F] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Coarse graining twice composes the two readouts. -/
lemma coarse_twice {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C]
    (P : Projectors A ι) (f : A → B) (g : B → C) (c : C) :
    (HS.coarse (HS.coarse P f) g).E c = (HS.coarse P (fun a => g (f a))).E c := by
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part]
  have h (b : B) : (if g b = c then ∑ a, if f a = b then P.E a else 0 else 0) =
      ∑ a, if f a = b then (if g (f a) = c then P.E a else 0) else 0 := by
    by_cases k : g b = c
    · rw [if_pos k]
      refine sum_congr rfl fun a _ => ?_
      by_cases e : f a = b
      · rw [if_pos e,if_pos e,e,if_pos k]
      · rw [if_neg e,if_neg e]
    · rw [if_neg k]
      refine (sum_eq_zero fun a _ => ?_).symm
      by_cases e : f a = b
      · rw [if_pos e,e,if_neg k]
      · rw [if_neg e]
  simp only [h]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp
variable [Field F] [DecidableEq F] (b : ScalePrice.Codes.Bundle F) (s : Fin 17 ↪ F)

def slimBundle : Dim17.Codes.Bundle F := ⟨b.slots,b.law,b.rational,b.hash⟩

/-- Forget all reply fields other than the line word. -/
def slimmed (M : Instruments F ι) (P : DigestView F ι) : Dim17.Wire.Instruments F ι where
  line w := HS.coarse (M.line w) Prod.fst
  batch := P
local notation "E₀" => (ground s)
local notation "E₁" => (Dim17.Codes.Bundle.geometry (slimBundle b) s)

lemma slim_scan (M : Instruments F ι) (P : DigestView F ι) (z : Point F) (w : Line F) (a : F) :
    ((Dim17.Channel.scan (E₁) (slimmed M P)).P z w).E a = ((scan (E₀) M).P z w).E a :=
  coarse_twice (M.line w) Prod.fst (Codes.scalar s z) a

lemma slim_mean (M : Instruments F ι) (P : DigestView F ι) (z : Point F) (a : F) :
    ((Dim17.Channel.scan (E₁) (slimmed M P)).M z).E a = ((scan (E₀) M).M z).E a := by
  change mix ((E₀).lines z).w (fun w =>
    ((Dim17.Channel.scan (E₁) (slimmed M P)).P z w).E a) = mix ((E₀).lines z).w _
  simp only [slim_scan]

lemma slim_reward (M : Instruments F ι) (P : DigestView F ι) (a : Option (Codes.Label F)) :
    Dim17.Grove.reward (Dim17.Channel.scan (E₁) (slimmed M P)) (Dim17.Grove.report s) a =
      reward (scan (E₀) M) (report s) a := by
  cases a with
  | none => rfl
  | some a =>
    change mix (Draw.uniform (Point F)).w (fun z =>
      ((Dim17.Channel.scan (E₁) (slimmed M P)).M z).E _) = mix (Draw.uniform (Point F)).w _
    simp only [slim_mean]
    rfl

/-- The same optimizer solves both label problems. -/
def slimPlayer {M : Instruments F ι} (P : DigestView F ι)
    (m : Player (scan (E₀) M) (report s)) :
    Dim17.Grove.Player (Dim17.Channel.scan (E₁) (slimmed M P)) (Dim17.Grove.report s) where
  T := m.T
  Z := m.Z
  lower a := (slim_reward b s M P a).trans_le (m.lower a)
  slack a := (m.slack a).trans (congrArg (_ * ·) (slim_reward b s M P a).symm)

lemma slim_fail {M : Instruments F ι} {N : Instruments F κ} (P : DigestView F ι)
    (Q : DigestView F κ) (m : Player (scan (E₀) M) (report s))
    (n : Player (scan (E₀) N) (report s)) (v : ι × κ → ℂ) :
    Dim17.Grove.fail₂ v (slimPlayer b s P m) (slimPlayer b s Q n) = fail₂ v m n := rfl

lemma slim_primary (M : Instruments F ι) (N : Instruments F κ) (P : DigestView F ι)
    (Q : DigestView F κ) (v : ι × κ → ℂ) :
    (E₁).rawP (slimmed M P) (slimmed N Q) v = strike (scan (E₀) M) (scan (E₀) N) v := by
  symm
  unfold strike Dim17.Wire.Geometry.rawP
  refine Draw.cong _ fun z => ?_
  simp only [← slim_mean b s M P,← slim_mean b s N Q,Dim17.Channel.mean_pair,← Draw.sum]
  change N₂ v - ((E₁).lines z).E (fun w => ((E₁).lines z).E (fun t =>
    ∑ a, pair v (((Dim17.Channel.scan (E₁) (slimmed M P)).P z w).E a)
      (((Dim17.Channel.scan (E₁) (slimmed N Q)).P z t).E a))) = _
  rw [← ((E₁).lines z).const (N₂ v),← Draw.sub]
  refine Draw.cong _ fun w => ?_
  rw [← ((E₁).lines z).const (N₂ v),← Draw.sub]
  exact Draw.cong _ fun t => ScalePrice.Channel.mismatch v ((slimmed M P).line w)
    ((slimmed N Q).line t) ((E₁).scalar z) ((E₁).scalar z)

lemma slim_report (M : Instruments F ι) (N : Instruments F κ) (P : DigestView F ι)
    (Q : DigestView F κ) (v : ι × κ → ℂ) :
    (E₁).rawJ (slimmed M P) (slimmed N Q) v =
      (reportLoss b (scan (E₀) M) Q v+reportLoss b (scan (E₀) N) P (reverse v))/2 := by
  unfold reportLoss Dim17.Wire.Geometry.rawJ
  simp only [Draw.product_E,div_eq_mul_inv,Draw.scale',Draw.add]
  refine congrArg (·*(2:ℝ)⁻¹) (congrArg₂ (·+·) ?_ ?_)
  · refine Draw.cong _ fun t => Draw.cong _ fun i => Draw.cong _ fun w => ?_
    simp only [slimmed,scan,HS.coarse,event_group_left]
    rfl
  · refine Draw.cong _ fun t => Draw.cong _ fun i => Draw.cong _ fun w => ?_
    simp only [slimmed,scan,HS.coarse,event_group_left,event_group_right]
    exact (reversed_event (P t) (N.line w) v _).symm

/-- The local estimate at the fixed chart, for every pair of optimal decoders. -/
theorem spent [CharP F 2] (q : Fintype.card F = 2^18) (k : ScalePrice.Hash.Masks F)
    (h : k.Fits b) (M : Instruments F ι) (N : Instruments F κ) (P : DigestView F ι)
    (Q : DigestView F κ) (m : Player (scan (E₀) M) (report s))
    (n : Player (scan (E₀) N) (report s)) (v : ι × κ → ℂ) :
    fail₂ v m n ≤ HalfGap.W.wp*strike (scan (E₀) M) (scan (E₀) N) v+
      HalfGap.W.wj*((reportLoss b (scan (E₀) M) Q v+
        reportLoss b (scan (E₀) N) P (reverse v))/2) := by
  let k' : Dim17.Hash.Masks F := ⟨k.atKey,k.fixed,k.joint⟩
  have h' : k'.Fits (slimBundle b) := ⟨h.1,h.2⟩
  have t := Dim17.Codes.priced q s (slimBundle b) k' h' ι κ (slimmed M P) (slimmed N Q)
    (slimPlayer b s P m) (slimPlayer b s Q n) v
  rw [slim_fail,slim_primary,slim_report] at t
  exact t

end MIPStar.GapFormal.HalfGap.Grove
end

/-! Recover the actual J event using the two original line and batch measurements. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire.Protocol
open Signal Image Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Finset Matrix Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2300
local notation "N₂" => Connes.Dinur.BridgeJoin.sq
variable {J W L ι κ F : Type} [Fintype W] [Nonempty W] [Fintype L]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {price : J → Penalty} {k T : ℝ}
  {e : Protocol (Addr W) F} {q : Schedule} {hq : 0 ≤ q}
  (S : Exposure (e.menu.game e.verify q hq) price ι κ)
  (P : Addr W → Projectors L ι) (Q : Addr W → Projectors L κ) (b : e.Ledger L)
open Exterior Moving
open ScalePrice (fair fair_E)
variable {r : Exterior.Rates} {d : HalfGap.Column} {n : Invoice}
open HalfGap.Grove
variable {A : Type} [Fintype A] {c : Curve.Chart F}
  (a : e.Ledger (Option A)) (i : Addr W)
local notation "D" => e.shape
local notation "M₁" => lineP S i
local notation "M₂" => lineQ S i
local notation "S₁" => scan D (M₁)
local notation "S₂" => scan D (M₂)
local notation "f₀" => fun u => a.reading (some u)
open Connes.Dinur.BridgeHybrid ScalePrice.Decoder

def digP : DigestView F ι := fun t => group (S.P (batch i t)).toProjectors (fun u => u.2.1)

def digQ : DigestView F κ := fun t => group (S.Q (batch i t)).toProjectors (fun u => u.2.1)
variable (b₀ : ScalePrice.Codes.Bundle F)

theorem joint_eq (hb : e.batches = Curve.bunch F b₀.law)
    (ht : e.atSlot = Curve.member b₀.slots) (hc : e.compress = fun t => b₀.hash t.2.2)
    (u : ι × κ → ℂ) :
    (reportLoss b₀ (S₁) (digQ S i) u + reportLoss b₀ (S₂) (digP S i) (reverse u))/2 =
      jointLoss S i u := by
  have l : reportLoss b₀ (S₁) (digQ S i) u =
      e.onJ (fun t s w => N₂ (jMiss S i t s w *ᵥ u)) := by
    unfold reportLoss onJ
    rw [hb]
    refine Draw.cong _ fun t => Draw.cong _ fun s => ?_
    simp only [ht,scan,shape]
    refine Draw.cong _ fun w => ?_
    rw [jMiss,outputMiss,losing_eq]
    simp only [digQ,HS.coarse,event_group,atHash,hc,atBatch,lineP]
    rw [ht]
  have r : reportLoss b₀ (S₂) (digP S i) (reverse u) =
      e.onJ (fun t s w => N₂ (jBack S i t s w *ᵥ u)) := by
    unfold reportLoss onJ
    rw [hb]
    refine Draw.cong _ fun t => Draw.cong _ fun s => ?_
    simp only [ht,scan,shape]
    refine Draw.cong _ fun w => ?_
    rw [jBack,outputMiss,losing_eq]
    simp only [digP,HS.coarse,event_group,atHash,hc,atBatch,lineQ]
    rw [ht]
    refine Eq.trans ?_ (reversed_event (S.P (batch i t)).toProjectors
      (S.Q (line i w)).toProjectors u _)
    congr 1
    funext x y
    exact decide_eq_decide.mpr ne_comm
  rw [l,r,jointLoss]
  simp only [onJ,div_eq_mul_inv,Draw.scale',Draw.add]

theorem decoder [CharP F 2] (size : Fintype.card F = 2^18) (pay : Spending b₀ D (f₀))
    (hb : e.batches = Curve.bunch F b₀.law)
    (ht : e.atSlot = Curve.member b₀.slots) (hc : e.compress = fun t => b₀.hash t.2.2)
    (ok : a.ok = Option.isSome) (h : Design c D (f₀)) :
    Supplies S a := by
  apply recover S a size ok h
  intro j m n u
  have t := pay ι κ (lineP S j) (lineQ S j) (digP S j) (digQ S j) m n u
  rw [joint_eq S j b₀ hb ht hc] at t
  rw [mixedLoss,← raw_primary]
  exact t

end MIPStar.GapFormal.HalfGap.Wire.Protocol
end

/-! The reduction to a single uniform estimate on the decoder. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400
set_option synthInstance.maxSize 4096
variable {J : Type} {price : J → Penalty} {k T : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open SumTest Codes Grove
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
  (size : Fintype.card F = 2^18)

theorem ready_quote (b : ScalePrice.Codes.Bundle F) (pay : ∀ s, Spending b (Grove.ground (F:=F) s) (Grove.report s)) :
    Quoted size (Grove.kit b) := by
  apply quote_ready
  intro E s D T U _ _ _ L q hq ι κ _ _ _ _ S
  exact Wire.Protocol.decoder S (L.ledger ((Grove.kit b).supplies size) size) b
    size (pay s) rfl rfl rfl rfl (Grove.design s size)

include size in
/-- The 38-bit batch seed is unchanged, including the diagonal correction. -/
theorem from_decoder [Algebra (ZMod 2) F]
    (pay : ∀ (b : ScalePrice.Codes.Bundle F) (m : ScalePrice.Hash.Masks F),
      m.Fits b → ∀ s, Spending b (Grove.ground (F:=F) s) (Grove.report s)) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  obtain ⟨b,m,g⟩ := ScalePrice.Hash.exists_bundle size
  exact from_quote size (Grove.kit b) (ready_quote size b (pay b m g))

end MIPStar.GapFormal.HalfGap
end
