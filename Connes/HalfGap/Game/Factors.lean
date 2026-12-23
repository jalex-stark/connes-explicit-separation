import Connes.HalfGap.Base
import Connes.HalfGap.Game.Charge
import Connes.HalfGap.Game.Compared
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Exclusive
import Connes.HalfGap.Game.Gate
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.PairedLine
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Game.Together
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! The two stack contractions and comparison with the auxiliary line. -/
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
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 4096
open ScalePrice.Decoder ScalePrice.Enlarge Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
local notation "Pts" => (Draw.uniform (Point F))
open HalfGap.Firth
open HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (v : ι × κ → ℂ)
local notation "τ" => ι × κ
local notation "τ₀" => A × ι × κ

def actor (e : Geometry F) (x : Point F) (w : Line F) :=
  (AL).pvm ((scan e M).P x w)

def other (e : Geometry F) (x : Point F) (w : Line F) :=
  (BR).pvm ((scan e N).P x w)
local notation "mA" => actor (κ:=κ) M e
local notation "mB" => other (ι:=ι) N e

/-- The actual stack of success factors, fixed given the address. -/
def column : Contraction (τ) (τ₀) :=
  assembly (fun a => (AL).op (m.E a)) fun u => by
    change ∑ a, N₂ (weight u (m.E a)) ≤ _
    simp only [weighted_sq,Player.gram_E,← pair_sum_l]
    exact (pair_le_l u m.good_le zero_le_one).trans_eq (pair_one u)

/-- The point-dependent stack before averaging. -/
def test (x : Point F) (w : Line F) : Contraction (τ) (τ₀) :=
  assembly (fun a => (AL).op (m.U a)*((mA) x w).E (f a x)) fun u => by
    simp only [← mulVec_mulVec]
    exact (drop m (fun j => ((mA) x w).E j *ᵥ u) (fun a => f a x)).trans_eq
      (Leakage.resolve ((mA) x w) u)
local notation "mD" => column (κ:=κ) M m
local notation "mT" => test (κ:=κ) M m

lemma column_apply : (mD).run v = Firth.join (fun a => weight v (m.E a)) := rfl

lemma test_apply (x : Point F) (w : Line F) :
    ((mT) x w).run v =
      Firth.join (fun a => weight (((mA) x w).E (f a x) *ᵥ v) (m.U a)) := by
  simp only [test,assembly,weight,mulVec_mulVec]

lemma mean_test (x : Point F) :
    (e.lines x).mean (fun w => ((mT) x w).run v) =
      Firth.join (fun a => localArray v M m a x) := by
  rw [show (fun w => ((mT) x w).run v) =
    (fun w => Firth.join (fun a =>
      weight (((mA) x w).E (f a x) *ᵥ v) (m.U a))) by funext w; rw [test_apply]]
  rw [join_mean (e.lines x) (fun a w => weight (((mA) x w).E (f a x) *ᵥ v) (m.U a))]
  unfold localArray Aat weight actor
  simp only [Actor.pvm,mulVec_mulVec,← apply_mix,Actor.mix_op,m_left]
  rfl

lemma mean_column :
    (Pts).mean (fun x => (e.lines x).mean (fun w => ((mT) x w).run v)) = (mD).run v := by
  simp_rw [mean_test M m v]
  rw [join_mean (Pts) (localArray v M m)]
  simp only [local_mean,column_apply]

/-- The array on the auxiliary line. -/
def remote (x : Point F) (w : Line F) :=
  Firth.join (fun a => ((mB) x w).E (f a x) *ᵥ weight v (m.U a))

def comparison (x : Point F) (w r : Line F) (u : ι × κ → ℂ) :=
  ∑ j, N₂ (((mA) x w).E j *ᵥ v - ((mB) x r).E j *ᵥ u)

lemma compare (x : Point F) (w r : Line F) (u : ι × κ → ℂ) :
    N₂ (((mT) x w).run v - remote M N m u x r) ≤ comparison (e:=e) M N v x w r u := by
  rw [test_apply,remote,join_sub,join_sq]
  refine le_trans (le_of_eq ?_) (drop m
    (fun j => ((mA) x w).E j *ᵥ v - ((mB) x r).E j *ᵥ u) (fun a => f a x))
  refine sum_congr rfl fun a _ => ?_
  change N₂ (_ - (BR).op _ *ᵥ weight _ _) = _
  rw [swap_weight]
  simp only [weight,Matrix.mulVec_sub]
  rfl

end MIPStar.GapFormal.HalfGap.Grove
end

/-! Variance on one auxiliary line. The motion to the common center is paid only once.
-/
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
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
open HalfGap.Firth
open HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (v : ι × κ → ℂ)
local notation "S₂" => (scan e N)
local notation "U₀" => (fun a => weight v (m.U a))
variable (U V : Line F → ι × κ → ℂ)
local notation "G₀" => (fun a => d.screen ι N a)
local notation "h₀" => (fun w a => Cloud.gate (d.screen ι N a) w)
local notation "U₁" => (fun w a => weight (V w) (m.U a))
local notation "Y₁" => (fun w t => remote M N m (V w) (point c w t) w)
local notation "L₀" => (badPred v m (S₂))

def billAt (w : Line F) := ∑ a, (h₀ w a).bad (U₁ w a)

lemma billAt_change (w : Line F) :
    √(billAt d M N m V w) ≤ √(∑ a, (h₀ w a).bad (U₀ a))+√(N₂ (V w-v)) := by
  have cost : ∑ a, N₂ (U₁ w a-U₀ a) ≤ N₂ (V w-v) := by
    simpa only [weight,Matrix.mulVec_sub] using sum_U (V w-v) m
  exact ((Costs.root (fun a => (h₀ w a).bad_nn (U₀ a))).plus
    (Costs.bound (fun _ => sq_nonnegative _) cost)).cover
      (fun _ => Gate.bad_nn _ _) (fun _ => Gate.bad_move _ _ _)

lemma billAt_price :
    √((Lns).E (billAt d M N m V)) ≤
      √((Lns).spread V v)+√(pair v m.failure 1)+√(L₀) := by
  have a := (Lns).lift_add (billAt_change d M N m v V)
    (fun _ => sum_nonneg fun _ _ => Gate.bad_nn _ _) (fun _ => sq_nonnegative _)
  rw [Draw.sum] at a
  refine a.trans ((add_le_add (transfer v d M N m) le_rfl).trans_eq ?_)
  unfold Draw.spread
  ring

include d in
lemma ratio_gate (w : Line F) :
    Moving.var (Par) (Y₁ w) ≤ h*billAt d M N m V w := by
  have g : (Y₁ w) =
      fun t => Firth.join fun a => (h₀ w a).sampled (U₁ w a) t := by
    simp only [remote,Gate.sampled,Design.single,other,Actor.pvm]
  rw [g,join_var (Par) (fun a => (h₀ w a).sampled (U₁ w a)),billAt,Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  have e := (h₀ w a).sampled_var (U₁ w a)
  rw [(G₀ a).uniform w] at e
  exact e

include d in
theorem auxiliary :
    √(within (Y₁)) ≤ √h*(√((Lns).spread V v)+√(pair v m.failure 1)+√(L₀)) := by
  have g := (Lns).mono (ratio_gate d M N m V)
  rw [Draw.scale] at g
  refine (sqrt_le_sqrt g).trans ?_
  rw [sqrt_mul h_pos.le]
  exact mul_le_mul_of_nonneg_left (billAt_price d M N m v V) (sqrt_nonneg _)

end MIPStar.GapFormal.HalfGap.Grove
end

/-! 
Subtract the conditional means inside the dual pairing, keeping the two norms separate.
-/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Firth
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {Z X ι κ : Type} [Fintype Z] [Fintype X] [Fintype ι] [Fintype κ]
variable (p : Draw Z) (k : Z → Draw X)
  (D : Contraction ι κ) (T : Z → X → Contraction ι κ)
  (M : Z → κ → ℂ) (U : X → ι → ℂ) (u : ι → ℂ)
local notation "b₀" => p.mean M
local notation "r₀" => residual p M
local notation "P₀" => together p k

def view (z : Z) := (k z).mean U

def output (z : Z) := (k z).mean fun w => (T z w).run (U w)

def base := P₀ fun z w => RI (difference D T (b₀) z w) (U w)

lemma base_bound (h : Centered p k D T) :
    base p k D T M U ≤
      √(normY p D M)*√(P₀ fun _ w => N₂ (U w-u)) := by
  refine le_trans (le_of_eq ?_) ((combined p k (difference D T (b₀))
    (fun _ w => U w-u)).trans (mul_le_mul_of_nonneg_right
      (sqrt_le_sqrt (price_difference p k D T M h)) (sqrt_nonneg _)))
  have e := zero p k D T h (b₀) u
  unfold together at e
  simp only [base,together,ip_sub_r,Draw.sub,e,sub_zero]

lemma centered_pair (x : ι → ℂ) :
    p.E (fun z => RI (D.back (r₀ z)) x) = 0 := by
  simp only [← D.adj,residual,ip_sub_l,Draw.sub,Draw.const,← Draw.ip_mean,sub_self]

lemma raw_bound (Y : Z → ι → ℂ) :
    p.E (fun z => RI (D.back (r₀ z)) (Y z)) ≤ √(normX p D M)*√(Moving.var p Y) := by
  have h := (p.mono fun z => D.dual (r₀ z)).trans (price_residual p D M)
  refine le_trans (le_of_eq ?_) ((paired p (fun z => D.back (r₀ z))
    (fun z => Y z-p.mean Y)).trans (mul_le_mul (sqrt_le_sqrt h)
      (sqrt_le_sqrt ?_) (sqrt_nonneg _) (sqrt_nonneg _)))
  · simp only [ip_sub_r,p.sub,centered_pair p D M,sub_zero]
  · exact le_of_eq (show p.spread Y (p.mean Y) = Moving.var p Y by
      rw [Draw.spread_eq,ip_self,Moving.var]; ring)

lemma negative_bound (Y : Z → κ → ℂ) :
    -(p.E fun z => RI (r₀ z) (Y z)) ≤ √(normX p D M)*√(Moving.var p Y) := by
  refine le_trans (le_of_eq ?_) ((paired p (r₀) (fun z => p.mean Y-Y z)).trans
    (mul_le_mul (sqrt_le_sqrt (price_residual p D M))
      (sqrt_le_sqrt ?_) (sqrt_nonneg _) (sqrt_nonneg _)))
  · have e : p.E (fun z => RI (r₀ z) (p.mean Y)) = 0 := by
      simp only [residual,ip_sub_l,p.sub,p.const,← p.ip_mean,sub_self]
    simp only [ip_sub_r,p.sub,e,zero_sub]
  · simp_rw [ScalePrice.Stack.flip_sub (p.mean Y)]
    exact le_of_eq (show p.spread Y (p.mean Y) = Moving.var p Y by
      rw [Draw.spread_eq,ip_self,Moving.var]; ring)

def discrepancy := P₀ fun z w =>
  RI (M z) (D.run (U w))-RI (M z) ((T z w).run (U w))

lemma split_discrepancy :
    discrepancy p k D T M U = base p k D T M U +
    p.E (fun z => RI (D.back (r₀ z)) (view k U z)) +
    -(p.E fun z => RI (r₀ z) (output k T U z)) := by
  unfold discrepancy base together
  rw [← sub_eq_add_neg,← p.add,← p.sub]
  apply p.cong
  intro z
  rw [view,output,Draw.mean_ip,Draw.mean_ip,← Draw.add,← Draw.sub]
  apply Draw.cong
  intro w
  simp only [difference,residual,ip_sub_l,← Contraction.adj]
  ring

theorem discrepancy_bound (h : Centered p k D T) :
    discrepancy p k D T M U ≤
      √(normY p D M)*√(P₀ fun _ w => N₂ (U w-u))+
      √(normX p D M)*√(Moving.var p (view k U))+
      √(normX p D M)*√(Moving.var p (output k T U)) := by
  rw [split_discrepancy]
  exact add_le_add (add_le_add (base_bound p k D T M U u h) (raw_bound p D M _))
    (negative_bound p D M _)
variable (C E : Z → X → ι → ℂ)

/-- The full-image projection is already included in C and E. -/
def Balance : Prop := ∀ z w, N₂ (M z) =
  RI (M z) ((T z w).run (C z w)) + RI (D.back (M z)) (E z w) +
  (RI (M z) (D.run (U w))-RI (M z) ((T z w).run (U w)))

lemma caught_bound :
    (P₀ fun z w => RI (M z) ((T z w).run (C z w))) ≤
      √(tested p M)*√(P₀ fun z w => N₂ (C z w)) := by
  refine (combined p k (fun z _ => M z) (fun z w => (T z w).run (C z w))).trans ?_
  simp only [together,Draw.const,tested]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (p.mono fun z => (k z).mono fun w => (T z w).cost _)) (sqrt_nonneg _)

lemma moved_bound :
    (P₀ fun z w => RI (D.back (M z)) (E z w)) ≤
      √(normX p D M)*√(P₀ fun z w => N₂ (E z w)) := by
  refine (combined p k (fun z _ => D.back (M z)) E).trans ?_
  simp only [together,Draw.const]
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt (price_back p D M)) (sqrt_nonneg _)

theorem account (h : Centered p k D T) (g : Balance D T M U C E) :
    tested p M ≤
      √(tested p M)*√(P₀ fun z w => N₂ (C z w))+
      √(normX p D M)*√(P₀ fun z w => N₂ (E z w))+
      √(normY p D M)*√(P₀ fun _ w => N₂ (U w-u))+
      √(normX p D M)*√(Moving.var p (view k U))+
      √(normX p D M)*√(Moving.var p (output k T U)) := by
  rw [add_assoc,add_assoc,← add_assoc (√(normY p D M)*_)]
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (caught_bound p k T M C)
    (moved_bound p k D M E)) (discrepancy_bound p k D T M U u h))
  unfold discrepancy together tested
  rw [← p.add,← p.add]
  refine p.cong fun z => ?_
  rw [← Draw.add,← Draw.add,← (k z).const (N₂ (M z))]
  exact (k z).cong (g z)

end MIPStar.GapFormal.HalfGap.Firth
end

/-! The Firth estimate before averaging over orientations. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Firth
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
variable {Z X ι κ : Type} [Fintype Z] [Fintype X] [Fintype ι] [Fintype κ]
variable (p : Draw Z) (k : Z → Draw X)
  (D : Contraction ι κ) (T : Z → X → Contraction ι κ)
  (M : Z → κ → ℂ) (U : X → ι → ℂ) (u : ι → ℂ)
local notation "P₀" => together p k
open Settlement
variable (C E : Z → X → ι → ℂ)
  (a b f l t : ℝ)

/-- The two-coordinate record for one orientation. -/
def entries : Side where
  finalLoss := t
  tested := tested p M
  primary := a
  caught := P₀ fun z w => N₂ (C z w)
  moved := P₀ fun z w => N₂ (E z w)
  variance := P₀ fun _ w => N₂ (U w-u)
  spread := b
  failure := f
  wrong := l

def pointPrice (a b f l : ℝ) :=
  2*Settlement.root*√a+√(Settlement.h/(1-W.s₀))*(√b+√f+√l)

/-- Combine the dual identity with the two conditional variance estimates. -/
theorem settle (hc : Centered p k D T) (hb : Balance D T M U C E)
    (ha : 0 ≤ a) (hs : 0 ≤ b) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (detect : (1-Settlement.h)*t ≤ tested p M)
    (line : Moving.var p (view k U) ≤ W.s₀*(P₀ fun _ w => N₂ (U w-u)))
    (point : √(Moving.var p (output k T U)) ≤ pointPrice a b f l) :
    (entries p k M U u C E a b f l t).Good := by
  refine ⟨p.nn (fun _ => sq_nonnegative _),ha,
    p.nn (fun _ => Draw.nn _ fun _ => sq_nonnegative _),
    p.nn (fun _ => Draw.nn _ fun _ => sq_nonnegative _),
    p.nn (fun _ => Draw.nn _ fun _ => sq_nonnegative _),hs,hf,hl,detect,
    normX p D M,normY p D M,normX_nn p D M,normY_nn p D M,sub_add_cancel _ _,?_⟩
  have e := sqrt_le_sqrt line
  rw [sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀)] at e
  refine (account p k D T M U u C E hc hb).trans ?_
  refine le_trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left e (sqrt_nonneg _)))
      (mul_le_mul_of_nonneg_left point (sqrt_nonneg _))) (le_of_eq ?_)
  simp only [entries,Side.due,pointPrice]
  ring

end MIPStar.GapFormal.HalfGap.Firth
end

/-! The two conditional variances needed by the full question. -/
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
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
open HalfGap.Firth
open HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (v : ι × κ → ℂ)
local notation "S₂" => (scan e N)
local notation "mT" => test (κ:=κ) M m
variable (U V : Line F → ι × κ → ℂ)
local notation "Y₁" => (fun w t => remote M N m (V w) (point c w t) w)
local notation "L₀" => (badPred v m (S₂))

def costP := (Pts).E fun z => (e.lines z).E fun w => (e.lines z).E fun r =>
  comparison (e:=e) M N (U w) z w r (V r)

def predicted (x : Point F) := (e.lines x).mean fun w => ((mT) x w).run (U w)

include d in
theorem nearby : dist c (predicted M m U) (Y₁) ≤ costP (e:=e) M N U V := by
  have change : dist c (predicted M m U) (Y₁) =
      (Pts).E (fun x => (e.lines x).E fun r =>
        N₂ (predicted M m U x-remote M N m (V r) x r)) := by
    conv_rhs => rw [d.lines,through_E]
    rfl
  rw [change,costP]
  refine Draw.mono _ fun x => ?_
  conv_rhs => rw [Draw.flip]
  refine Draw.mono _ fun r => ?_
  rw [predicted,← mean_const (e.lines x) (remote M N m (V r) x r),← mean_diff]
  exact (Draw.jensen _ _).trans (Draw.mono _ fun w => compare M N m (U w) x w r (V r))
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Use both directions of centered incidence. -/
theorem conditional {δ : Type} [Fintype δ] (c : Chart F)
    (a : Point F → δ → ℂ) (b : Line F → F → δ → ℂ) :
    √(1-HalfGap.W.s₀)*√(Moving.var (Pts) a) ≤ √(dist c a b)+√(within b) := by
  have e := vector_along c q a
  rw [← sqrt_mul Settlement.gap.le]
  refine le_trans (b:=√((Lns).E fun w => Moving.var (Par) fun t => a (point c w t)))
    (sqrt_le_sqrt ?_) ?_
  · linarith only [e,variance_split c a]
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => a (point c w t)) (b w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)
include d

theorem point_charge :
    √(Moving.var (Pts) (predicted M m U)) ≤
      pointPrice (costP (e:=e) M N U V/2) ((Lns).spread V v) (pair v m.failure 1) (L₀) := by
  have g := (conditional q c (predicted M m U) (Y₁)).trans
    (add_le_add (sqrt_le_sqrt (nearby d M N m U V)) (auxiliary d M N m v V))
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr Settlement.gap)
  refine g.trans_eq ?_
  have a : √(1-HalfGap.W.s₀)*(2*Settlement.root) = √2 := by
    apply (sq_eq_sq₀ (by have k := Settlement.root_pos; positivity)
      (sqrt_nonneg _)).mp
    rw [mul_pow,mul_pow,sq_sqrt Settlement.gap.le,Settlement.root_sq,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp [Settlement.gap.ne']
    <;> ring
  have b : √(1-HalfGap.W.s₀)*√(Settlement.h/(1-HalfGap.W.s₀)) = √h := by
    rw [← sqrt_mul Settlement.gap.le,mul_div_cancel₀ _ Settlement.gap.ne']
    rfl
  rw [pointPrice,mul_add (√(1-HalfGap.W.s₀)),← mul_assoc,a,← mul_assoc,b,
    ← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring_nf

/-- Apply centered incidence to a function of the sampled line. -/
lemma line_charge :
    Moving.var (Pts) (fun x => (e.lines x).mean U) ≤ HalfGap.W.s₀*(Lns).spread U v := by
  refine le_trans (b:=HalfGap.W.s₀*Moving.var (Lns) U) ?_
    (mul_le_mul_of_nonneg_left (var_at _ _ _) (by norm_num [HalfGap.W.s₀]))
  simp only [var_coords,d.lines,Finset.mul_sum,mul_add,(mean_coords ..).1,(mean_coords ..).2]
  exact sum_le_sum fun i _ => add_le_add
    (line_bound c q fun w => (U w i).re) (line_bound c q fun w => (U w i).im)

end MIPStar.GapFormal.HalfGap.Grove
end

/-! Restrict both comparisons to the full image and the marked outcome. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open ScalePrice.Decoder ScalePrice.Enlarge Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
variable [DecidableEq F] (P : Lens A ι) (Q : Lens B κ) (p : A → F) (r : B → F)
  (j : F) (U V : ι × κ → ℂ) (X Y : Op ι)

def out := (1 : Op κ)-BridgeHybrid.part Q.toProjectors r j

def rightMap := (BR).op Q.cut

def tag := (BR).op (out Q r j) *ᵥ weight V X
local notation "K" => Actor.op (BR) (out Q r j)
local notation "Q₀" => (rightMap (ι:=ι) Q)
local notation "v₀" => tag Q r j V X
local notation "A₀" => BridgeHybrid.part P.toProjectors p j
local notation "J" => losing P Q (fun a b => decide (p a ≠ r b))

lemma out_orth : Orth (out Q r j) :=
  orth_complement (HS.orth (HS.coarse Q.toProjectors r) j)

lemma tag_orth : Orth K :=
  Orth.tensor (P:=1) ⟨conjTranspose_one,Matrix.one_mul _⟩ (out_orth Q r j)

lemma tag_inner : N₂ (v₀) = RI (v₀) (weight V X) := by
  rw [tag,(tag_orth (ι:=ι) Q r j).energy,ip_sym]

lemma tag_sq : N₂ (v₀) = pair V (Bridge.gram X) (out Q r j) := by
  rw [tag,(tag_orth (ι:=ι) Q r j).energy,← weighted_pair]
  rfl

lemma cut_out : Q.cut * out Q r j = out Q r j * Q.cut := by
  rw [out,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1
  rw [BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  split
  · exact Q.commute a
  · simp

lemma keep (fixed : Q₀ *ᵥ V = V) : Q₀ *ᵥ (v₀) = v₀ := by
  rw [tag,rightMap,mulVec_mulVec,← map_mul,cut_out,map_mul,← mulVec_mulVec,swap_weight]
  rw [show (BR).op Q.cut *ᵥ V = V from fixed]

lemma tagged_move (fixed : Q₀ *ᵥ V = V) :
    RI (v₀) (weight (Q₀ *ᵥ U) Y) = RI (v₀) (weight U Y) := by
  have h : Orth Q₀ := Orth.tensor (P:=1) ⟨conjTranspose_one,Matrix.one_mul _⟩
    ⟨Q.hermitian,Q.twice⟩
  rw [rightMap,← swap_weight]
  exact h.reduce _ _ (keep Q r j V X fixed)

/-- On a matching local component and a mismatching remote component the referee loses. -/
lemma mismatch_part : (A₀ ⊗ₖ out Q r j)*J = A₀ ⊗ₖ out Q r j := by
  apply BridgeWalsh.proj_ext (BridgeWalsh.product P.toProjectors Q.toProjectors)
  rintro ⟨a,b⟩
  rw [Matrix.mul_assoc,losing,select_apply]
  simp only [decide_eq_true_eq,ne_eq]
  split
  · rfl
  · rename_i h
    have h := not_not.mp h
    rw [Matrix.mul_zero]
    change 0 = _ * (P.E a ⊗ₖ Q.E b)
    rw [← mul_kronecker_mul,out,Matrix.sub_mul,Matrix.one_mul]
    simp only [BridgeHybrid.part_mul,h]
    split <;> simp

lemma tagged_test :
    RI (v₀) (weight ((AL).op A₀ *ᵥ (J *ᵥ U)) Y) =
    RI (v₀) (weight ((AL).op A₀ *ᵥ U) Y) := by
  have e : K *ᵥ (v₀) = v₀ := (tag_orth (ι:=ι) Q r j).applied _
  rw [← (tag_orth (ι:=ι) Q r j).reduce _ _ e,
    ← (tag_orth (ι:=ι) Q r j).reduce _ (weight ((AL).op A₀ *ᵥ U) Y) e,
    swap_weight,swap_weight]
  have r₁ : K * (AL).op A₀ = A₀ ⊗ₖ out Q r j := by
    rw [← (Actor.apart A₀ (out Q r j)).eq]
    change (A₀ ⊗ₖ (1:Op κ)) * (1 ⊗ₖ _) = _
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  simp only [mulVec_mulVec,← Matrix.mul_assoc,r₁,mismatch_part]

end MIPStar.GapFormal.HalfGap.Grove
end

/-! A packet and its independent selector sample the uniform marked point. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
local notation "RI" => Connes.Dinur.BridgeWalsh.ip
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open ScalePrice.Decoder ScalePrice.Enlarge Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
open HalfGap.Firth
open HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (v : ι × κ → ℂ)
local notation "S₂" => (scan e N)
local notation "mD" => column (κ:=κ) M m
local notation "mT" => test (κ:=κ) M m

abbrev Marked (F : Type) := Packet F × F

def marks (F : Type) [Fintype F] [Nonempty F] :=
  (HalfGap.Wire.Protocol.data F).product (Draw.uniform F)

def position (z : Marked F) := pointAt z.1.1 z.2

def chooseLine (e : Geometry F) (z : Marked F) := e.lines (position z)
local notation "R₀" => marks F
local notation "K₀" => chooseLine e

omit [DecidableEq F] in
lemma positions (g : Point F → ℝ) :
    (R₀).E (fun z => g (position z)) = (Pts).E g := by
  simp only [marks,HalfGap.Wire.Protocol.data,Draw.product_E,position,Draw.const]
  exact selector _

omit [DecidableEq F] in
lemma var_positions {δ : Type} [Fintype δ] (g : Point F → δ → ℂ) :
    Moving.var (R₀) (fun z => g (position z)) = Moving.var (Pts) g := by
  have h : (R₀).mean (fun z => g (position z)) = (Pts).mean g := by
    funext i
    apply Complex.ext
    · rw [(mean_coords ..).1,(mean_coords ..).1,positions (fun x => (g x i).re)]
    · rw [(mean_coords ..).2,(mean_coords ..).2,positions (fun x => (g x i).im)]
  rw [Moving.var,Moving.var,h,positions (fun x => N₂ (g x))]

include d in
lemma var_cost (U : Line F → ι × κ → ℂ) :
    together (R₀) (K₀) (fun _ w => N₂ (U w-v)) = (Lns).spread U v := by
  unfold together chooseLine
  rw [positions (fun x => (e.lines x).E (fun w => N₂ (U w-v))),d.lines]
  exact passed c _

def offered (z : Marked F) := (mT) (position z)

lemma centered_test : Centered (R₀) (K₀) (mD) (offered (κ:=κ) M m) := by
  intro y u
  unfold together chooseLine offered
  rw [positions (fun x => (e.lines x).E (fun w => RI y (((mT) x w).run u)))]
  rw [← mean_column M m u]
  simp only [Draw.mean_ip]
variable (U V : Line F → ι × κ → ℂ) [CharP F 2] (q : Fintype.card F = 2^18)
include q d

lemma sample_line :
    Moving.var (R₀) (view (K₀) U) ≤
      HalfGap.W.s₀*together (R₀) (K₀) (fun _ w => N₂ (U w-v)) := by
  rw [var_cost d v U]
  unfold view chooseLine
  rw [var_positions (fun x => (e.lines x).mean U)]
  exact line_charge d v U q

lemma sample_point :
    √(Moving.var (R₀) (output (K₀) (offered (κ:=κ) M m) U)) ≤
      pointPrice (costP (e:=e) M N U V/2) ((Lns).spread V v)
        (pair v m.failure 1) (badPred v m (S₂)) := by
  change √(Moving.var (R₀) (fun z => predicted M m U (position z))) ≤ _
  rw [var_positions (predicted M m U)]
  exact point_charge d M N m v U V q

end MIPStar.GapFormal.HalfGap.Grove
end
