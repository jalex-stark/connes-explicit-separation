import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Exclusive
import Connes.HalfGap.Game.Factors
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.Gate
import Connes.HalfGap.Game.GrovePlayer
import Connes.HalfGap.Game.Incidence
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.PairedLine
import Connes.HalfGap.Game.Role
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Together
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! The measured discrepancy and its two exact insertions on the full image. -/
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
open HalfGap.Firth HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F} (d : Design c e f)
  (P : Line F → Lens (Reply F) ι) (Q : Packet F → Lens (Reply F) κ)
  (N : Instruments F κ)
local notation "M₀" => (Instruments.mk (fun w => Lens.toProjectors (P w)) : Instruments F ι)
variable (m : Player (scan e (Instruments.mk fun w => (P w).toProjectors)) f)
  (U V : Line F → ι × κ → ℂ) (B₀ : Packet F → ι × κ → ℂ) (v : ι × κ → ℂ)
local notation "mD" => column (κ:=κ) (M₀) m
local notation "mT" => test (κ:=κ) (M₀) m
local notation "Z₀" => offered (κ:=κ) (M₀) m
local notation "readAt" => HalfGap.Wire.Protocol.point

lemma part_join {Y δ : Type} (T : Y → δ → ℂ) (a : Y) :
    Firth.part (Firth.join T) a = T a := rfl

def diagnostic (z : Marked F) :=
  Firth.join fun a => tag (Q z.1) (readAt z.2) (f a (position z)) (B₀ z.1) (m.E a)

def projected (z : Marked F) (w : Line F) :=
  rightMap (Q z.1) *ᵥ (losing (P w) (Q z.1)
    (fun a b => decide (e.scalar (position z) a ≠ readAt z.2 b)) *ᵥ U w)

def motion (z : Marked F) (w : Line F) :=
  rightMap (Q z.1) *ᵥ (B₀ z.1-U w)
local notation "raw" => diagnostic P Q m B₀
local notation "obs" => projected (e:=e) P Q U
local notation "step" => motion Q U B₀

lemma initial (z : Marked F) :
    N₂ (raw z) = RI (raw z) ((mD).run (B₀ z.1)) := by
  rw [column_apply,diagnostic,join_sq,spread_join]
  exact sum_congr rfl fun _ _ => tag_inner _ _ _ _ _
variable (fix : ∀ z, rightMap (Q z) *ᵥ B₀ z = B₀ z)
include fix

lemma shift (z : Marked F) (w : Line F) :
    RI ((mD).back (raw z)) (step z w) =
    RI (raw z) ((mD).run (B₀ z.1))-RI (raw z) ((mD).run (U w)) := by
  rw [← Contraction.adj,column_apply,column_apply,column_apply,spread_join,spread_join,
    spread_join,← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  dsimp only [motion,diagnostic,part_join]
  rw [tagged_move _ _ _ _ _ _ _ (fix _)]
  simp only [weight,Matrix.mulVec_sub,ip_sub_r]

lemma on_image (z : Marked F) (w : Line F) :
    RI (raw z) (((mT) (position z) w).run (obs z w)) =
    RI (raw z) (((mT) (position z) w).run (U w)) := by
  rw [test_apply,test_apply,spread_join,spread_join]
  refine sum_congr rfl fun a _ => ?_
  dsimp only [part_join,diagnostic,projected]
  have g : ∀ X : Op ι, ∀ y : ι × κ → ℂ,
      (AL).op X *ᵥ (rightMap (Q z.1) *ᵥ y) =
        rightMap (Q z.1) *ᵥ ((AL).op X *ᵥ y) := by
    intro X y
    rw [rightMap,mulVec_mulVec,mulVec_mulVec,(Actor.apart _ _).eq]
  change RI _ (weight ((AL).op _ *ᵥ _) _) = _
  rw [g,tagged_move _ _ _ _ _ _ _ (fix _)]
  exact tagged_test (P w) (Q z.1) (e.scalar (position z)) (readAt z.2) (f a (position z))
    (U w) (B₀ z.1) (m.E a) (m.U a)

theorem balance : Balance (mD) (Z₀) (raw) U (obs) (step) := by
  intro z w
  rw [offered,shift P Q m U B₀ fix,on_image P Q m U B₀ fix,initial]
  ring

end MIPStar.GapFormal.HalfGap.Grove
end

/-! Detect final boundary disagreement by a hidden selector sampled after the packet. -/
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
local notation "Par" => (Draw.uniform F)
open HalfGap.Firth HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F} (d : Design c e f)
  (P : Line F → Lens (Reply F) ι) (Q : Packet F → Lens (Reply F) κ)
  (N : Instruments F κ)
variable (m : Player (scan e (Instruments.mk fun w => (P w).toProjectors)) f)
  (U V : Line F → ι × κ → ℂ) (B₀ : Packet F → ι × κ → ℂ) (v : ι × κ → ℂ)
local notation "R₀" => marks F
local notation "readAt" => HalfGap.Wire.Protocol.point
local notation "raw" => diagnostic P Q m B₀
variable (bad : Packet F → Reply F → Option A → Bool)

def penalty := (HalfGap.Wire.Protocol.data F).E fun z =>
  Padding.mass m.measurement (Q z).toProjectors (B₀ z) (bad z)

def tally (z : Packet F) (a : A) (u : Reply F) :=
  pair (B₀ z) (m.success a) ((Q z).E u)

def Detected (f : A → Point F → F) (bad : Packet F → Reply F → Option A → Bool) : Prop :=
  (∀ z u, bad z u none = false) ∧
  ∀ z u a, bad z u (some a) = true →
    (Par).E (fun t => if f a (pointAt z.1 t) = readAt t u then 1 else 0) ≤ h

lemma energy_test (z : Packet F) (t : F) :
    N₂ (raw (z,t)) = ∑ a, ∑ u,
      if f a (pointAt z.1 t) ≠ readAt t u then tally P Q m B₀ z a u else 0 := by
  rw [diagnostic,join_sq]
  refine sum_congr rfl fun a _ => ?_
  rw [tag_sq,m.gram_E]
  exact ScalePrice.Grove.wrong_scalar (B₀ z) (m.success a) (Q z).toProjectors
    (f a (pointAt z.1 t)) (readAt t)
variable (g : Detected f bad)
include g

lemma single_detect (z : Packet F) (a : A) (u : Reply F) :
    (1-h)*(if bad z u (some a) then tally P Q m B₀ z a u else 0) ≤
    (Par).E (fun t => if f a (pointAt z.1 t) ≠ readAt t u then
      tally P Q m B₀ z a u else 0) := by
  have nn : 0 ≤ tally P Q m B₀ z a u := pair_nn _ (m.success_pos a) ((Q z).pos u)
  split
  · rename_i h₁
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left (g.2 z u a h₁) 1) nn).trans_eq ?_
    rw [← (Par).const (1:ℝ),← Draw.sub,← Draw.scale']
    apply Draw.cong
    intro t
    by_cases e : f a (pointAt z.1 t) = readAt t u <;> simp [e,Draw.const]
  · rw [mul_zero]
    exact Draw.nn _ fun _ => by split <;> first | exact nn | exact le_rfl

theorem detect :
    (1-h)*penalty P Q m B₀ bad ≤ Firth.tested (R₀) (raw) := by
  rw [penalty,← Draw.scale,Firth.tested,marks,Draw.product_E]
  refine Draw.mono _ fun z => ?_
  rw [Padding.mass,Fintype.sum_option]
  simp only [g.1,Bool.false_eq_true,if_false,sum_const_zero,zero_add,Finset.mul_sum,
    energy_test,Draw.sum]
  exact sum_le_sum fun a _ => sum_le_sum fun u _ => single_detect P Q m B₀ bad g z a u

end MIPStar.GapFormal.HalfGap.Grove
end

/-! The Firth comparison for one orientation and an arbitrary fixed address pair. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Grove
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
open ScalePrice HS HalfGap.Wire
open ScalePrice.Channel hiding primary mean_pos mean_le mean_star mean_sq scan
open ScalePrice.Leakage hiding Scan
open ScalePrice.Grove (flip_pair weighted_jensen sandwich_le discard reflect_le spectrum_lower)
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open ScalePrice.Decoder ScalePrice.Enlarge Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
local notation "Lns" => (Draw.uniform (Line F))
open HalfGap.Firth HalfGap.Curve
variable [Field F] [DecidableEq F]
  {c : Chart F} {e : Geometry F} {f : A → Point F → F} (d : Design c e f)
  (P : Line F → Lens (Reply F) ι) (Q : Packet F → Lens (Reply F) κ)
  (N : Instruments F κ)
local notation "M₀" => (Instruments.mk (fun w => Lens.toProjectors (P w)) : Instruments F ι)
variable (m : Player (scan e (Instruments.mk fun w => (P w).toProjectors)) f)
  (U V : Line F → ι × κ → ℂ) (B₀ : Packet F → ι × κ → ℂ) (v : ι × κ → ℂ)
local notation "R₀" => marks F
local notation "K₀" => chooseLine e
local notation "mD" => column (κ:=κ) (M₀) m
local notation "Z₀" => offered (κ:=κ) (M₀) m
local notation "raw" => diagnostic P Q m B₀
local notation "obs" => projected (e:=e) P Q U
local notation "step" => motion Q U B₀
local notation "baseLoss" => costP (e:=e) (M₀) N U V
variable (bad : Packet F → Reply F → Option A → Bool)

def docket :=
  Firth.entries (R₀) (K₀) (raw) U v (obs) (step) ((baseLoss)/2)
    ((Lns).spread V v) (pair v m.failure 1) (badPred v m (scan e N)) (penalty P Q m B₀ bad)
include d

theorem clear [CharP F 2] (q : Fintype.card F = 2^18)
    (fix : ∀ z, rightMap (Q z) *ᵥ B₀ z = B₀ z)
    (g : Detected f bad) : (docket P Q N m U V B₀ v bad).Good := by
  apply Firth.settle _ _ (mD) (Z₀)
  · exact centered_test (M₀) m
  · exact balance P Q m U B₀ fix
  · exact div_nonneg (Draw.nn _ fun _ => Draw.nn _ fun _ => Draw.nn _ fun _ =>
      sum_nonneg fun _ _ => sq_nonnegative _) (by norm_num)
  · exact Draw.spread_nn _ _ _
  · exact pair_nn _ m.failure_pos zero_le_one
  · exact bad_pos v m (scan e N)
  · exact detect P Q m B₀ bad g
  · exact sample_line d v U q
  · exact sample_point d (M₀) N m v U V q

lemma variance_docket :
    (docket P Q N m U V B₀ v bad).variance = (Lns).spread U v :=
  var_cost d v U

end MIPStar.GapFormal.HalfGap.Grove
end

/-! A biased flip describes both shared-index distributions. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096

abbrev coin := Draw.uniform Bool

lemma toss (f : Bool → ℝ) : coin.E f = (f false+f true)/2 := ScalePrice.coin_E f

def bias (a : ℝ) (ha : 0 ≤ a := by norm_num) (hb : a ≤ 1 := by norm_num) : Draw Bool where
  w b := if b then a else 1-a
  pos b := by cases b <;> simp [ha,hb]
  total := by rw [Fintype.sum_bool]; simp

lemma bias_E (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) (f : Bool → ℝ) :
    (bias a ha hb).E f = (1-a)*f false+a*f true := by
  simp only [Draw.E,bias,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,add_comm]

abbrev Mark := Bool × Bool

def atBit {X : Type} (s : X × X) (b : Bool) := if b then s.2 else s.1

def rel (p : Draw Bool) : Draw Mark :=
  coin.bind (fun i => p.map (fun b => (i,xor i b)))

lemma related (p : Draw Bool) (f : Mark → ℝ) :
    (rel p).E f =
      coin.E fun i => coin.E fun j => 2*p.w (xor i j)*f (i,j) := by
  simp only [rel,Draw.bind_E,Draw.map_E,toss]
  simp [Draw.E]
  ring

lemma marginal (p : Draw Bool) (f : Bool → ℝ) :
    (rel p).E (fun x => f x.1) = coin.E f ∧ (rel p).E (fun x => f x.2) = coin.E f := by
  simp only [rel,Draw.bind_E,Draw.map_E,Draw.const,true_and]
  rw [Draw.flip]
  refine (Draw.cong _ (g:=fun _ => coin.E f) fun b => ?_).trans (Draw.const ..)
  cases b <;> simp [toss,add_comm]

def choices (θ : Draw Bool) (i j : Bool) (f : Bool → Bool → ℝ) :=
  if i = j then θ.E (fun u => f u u) else θ.E (fun u => θ.E (f u))

lemma choose (θ : Draw Bool) (i j : Bool) (f : Bool → Bool → ℝ) :
    (θ.product θ).E (fun x => f (atBit x i) (atBit x j)) = choices θ i j f := by
  cases i <;> cases j <;>
    simp only [Draw.product_E,atBit,choices,Bool.false_eq_true,Bool.true_eq_false,if_true,
      if_false,Draw.const]
  exact Draw.flip _ _ _

inductive Form | line | full | pref | idle
  deriving DecidableEq, Fintype
open Form

def s : ℝ := 459/512

def b : ℝ := 53/512

def a : ℝ := 25/64

def l := s*a

def f := s*(1-a)/2

def πP := s*l*(1+a)/2

def πA := l*f/2

def πR := s*f*(2-a)

def πC := 3*πR/4

def πB := πR/8

def amt : Form → ℝ
  | line => l
  | full | pref => f
  | idle => b

def wt : Form → Form → ℝ
  | idle, x => b*amt x
  | x, idle => amt x*b
  | line, line => πP
  | line, _ | _, line => πA
  | full, full | pref, pref => πB
  | _, _ => πC/2

def idem := bias 1

def flipL := bias (25/89)

def flipR := bias (39/103)

def flipC := bias (1/3)

def onDuty := bias (459/512)

def shade := bias (25/64)

def byIndex : Form → Form → Draw Bool
  | idle, _ | _, idle => coin
  | line, line => flipL
  | line, _ | _, line => idem
  | _, _ => flipR

def byRole : Form → Form → Draw Bool
  | full, full | pref, pref => idem
  | full, pref | pref, full => flipC
  | _, _ => coin

def key (x y : Form) : Draw (Mark × Mark) :=
  ((rel (byIndex x y)).product (rel (byRole x y))).map
    fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2))

abbrev Entry := Form × Mark

def table (g : Entry → Entry → ℝ) :=
  ∑ x, ∑ y, wt x y * (key x y).E fun z => g (x,z.1) (y,z.2)

lemma forms (g : Form → ℝ) : ∑ x, g x = g line+g full+g pref+g idle := by
  rw [show (univ : Finset Form) = {idle,pref,full,line} by decide]
  simp
  ring

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Linear payments for the moved comparisons and the paired endpoints. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Real
set_option maxHeartbeats 1000000

/-- A price for one decoder and one physical placement at an address. -/
def subtotal (x z p : ℝ) := 2.023*x+15.6*z+23.5*p

lemma inputs {p y x z : ℝ} (hp : 0 ≤ p)
    (h : x ≤ 2*16.4^2*y) (k : (1-4/1000)*√z ≤ √(2*y)+4/1000*√x)
    (v : y ≤ 1.63*p) : subtotal x z y ≤ 1879*p := by
  have hx := sqrt_le_sqrt (h.trans (mul_le_mul_of_nonneg_left v (by norm_num)))
  have hv := sqrt_le_sqrt (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 2 by norm_num))
  rw [← mul_assoc,sqrt_mul (by norm_num)] at hx
  rw [← mul_assoc,sqrt_mul (show (0:ℝ) ≤ 2*1.63 by norm_num)] at hv
  have j : √z ≤ 1.94*√p := by
    linarith only [hx,hv,k,sqrt_nonneg p,
      mul_le_mul_of_nonneg_right (show √(2*16.4^2*1.63) ≤ 29.62 from
        sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg p),
      mul_le_mul_of_nonneg_right (show √(2*1.63) ≤ 1.806 from
        sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) (sqrt_nonneg p)]
  have w := (sqrt_le_iff.mp j).2
  rw [mul_pow,sq_sqrt hp] at w
  unfold subtotal
  linarith only [h,v,w,hp]

lemma term_payment (x y z a l : ℝ) :
    41/6*(x+y+2*z+a+l)^2 ≤
      15.6*x^2+23.5*y^2+182*z^2+205.5*a^2+91*l^2 := by
  have h : 9.36*(x+y)^2 ≤ 15.6*x^2+23.5*y^2 := by
    linarith only [sq_nonneg (15.6*x-23.5*y),sq_nonneg x,sq_nonneg y]
  have k : 7.75*(x+y+2*z)^2 ≤ 9.36*(x+y)^2+182*z^2 := by
    linarith only [sq_nonneg (9.36*(x+y)-91*z),sq_nonneg (x+y),sq_nonneg z]
  have v : 7.46*(x+y+2*z+a)^2 ≤ 7.75*(x+y+2*z)^2+205.5*a^2 := by
    linarith only [sq_nonneg (7.75*(x+y+2*z)-205.5*a),sq_nonneg (x+y+2*z),sq_nonneg a]
  have w : 41/6*(x+y+2*z+a+l)^2 ≤ 7.46*(x+y+2*z+a)^2+91*l^2 := by
    linarith only [sq_nonneg (7.46*(x+y+2*z+a)-91*l),sq_nonneg (x+y+2*z+a),sq_nonneg l]
  linarith only [h,k,v,w]

lemma second_payment {c f : ℝ} (hc : 0 ≤ c) (hf : 0 ≤ f) :
    41/6*(17.73*√c+2.04*√f)^2 ≤ 2544*c+230*f := by
  linarith only [sq_nonneg (143*√c-112*√f),sq_sqrt hc,sq_sqrt hf,hc,hf]

lemma end_payment {u i j y : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ j) (hy : 0 ≤ y)
    (h : √u ≤ √i+√y+√j) :
    u ≤ 99/100*(41/20*i+41/20*j+75*y) := by
  linarith only [(sqrt_le_iff.mp h).2,sq_sqrt hi,sq_sqrt hj,sq_sqrt hy,hi,hj,hy,
    sq_nonneg (√i-√j),sq_nonneg (√i+√j-71*√y)]

lemma cross_payment {u b f : ℝ} (hb : 0 ≤ b) (hf : 0 ≤ f)
    (h : √u ≤ √(2*b)+√f) : 75*u ≤ 420*b+120*f := by
  linarith only [(sqrt_le_iff.mp h).2,sq_sqrt (show 0 ≤ 2*b by positivity),sq_sqrt hf,
    sq_nonneg (7*√(2*b)-4*√f),hb,hf]

lemma one_window {m x z p a l c f i y u b g k : ℝ}
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hz : 0 ≤ z) (hp : 0 ≤ p) (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hc : 0 ≤ c) (hf : 0 ≤ f)
    (mj : √y ≤ √x+√m) (pj : √b ≤ √z+√m) (cj : √g ≤ √p+√m)
    (aj : √k ≤ √(2*a)+√l) (tj : √u ≤ √b+√g+√k)
    (ij : i ≤ 5/3*(u+(17.73*√c+2.04*√f)^2)) :
    2*(y+41/20*i) ≤ subtotal x z p+358*m+91*l+411*a+2544*c+230*f := by
  have v : 2*y ≤ 2.023*x+176*m := by
    linarith only [(sqrt_le_iff.mp mj).2,sq_sqrt hx,sq_sqrt hm,hx,hm,
      sq_nonneg (2*√x-174*√m)]
  have w : √u ≤ √z+√p+2*√m+√(2*a)+√l := by linarith only [pj,cj,aj,tj]
  have t := term_payment (√z) (√p) (√m) (√(2*a)) (√l)
  rw [sq_sqrt hz,sq_sqrt hp,sq_sqrt hm,sq_sqrt (show 0 ≤ 2*a by positivity),sq_sqrt hl] at t
  unfold subtotal
  linarith only [v,t,(sqrt_le_iff.mp w).2,ij,second_payment hc hf]

lemma two_windows {u x z p a a' l l' c c' f f' i j : ℝ}
    (hi : 2*i ≤ x+358*u+91*l+411*a+2544*c+230*f')
    (hj : 2*j ≤ z+358*u+91*l'+411*a'+2544*c'+230*f)
    (hk : (x+z)/2 ≤ 1879*p) (hu : u ≤ (l+l')/2) :
    i+j ≤ 1879*p+449*((l+l')/2)+411*((a+a')/2)+2544*((c+c')/2)+230*((f+f')/2) := by
  linarith only [hi,hj,hk,hu]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Group independent uniform draws into fixed alias data and the binary choices. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Nonempty A] [Nonempty C] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

def Mix (p : Draw B) (e : A → B → X) :=
  ∀ f, (U X).E f = (U A).E (fun a => p.E (fun b => f (e a b)))

def duo (e : A → B → X) (d : C → D → Y) (x : A × C) (y : B × D) :=
  (e x.1 y.1,d x.2 y.2)

lemma Mix.both {p : Draw B} {q : Draw D} {e : A → B → X} {d : C → D → Y}
    (h : Mix p e) (k : Mix q d) : Mix (p.product q) (duo e d) := by
  intro f
  rw [uniform_prod,h,uniform_prod]
  refine Draw.cong _ fun a => ?_
  simp only [Draw.product_E,duo]
  rw [Draw.flip,k]
  exact Draw.cong _ fun _ => Draw.flip _ _ _

abbrev Toss := Bool × Bool × Bool

abbrev Token := Fin 3 × Fin 53 × Step

abbrev Private := Token × Fin 128

abbrev Proposal := Fin 25 × Fin 39 × Fin 4096

def duty := coin.product (coin.product onDuty)

def send (a : Token) (t : Bool) (j : Step) : Ticket :=
  if t then .inl (a.1,j) else .inr a.2.1
variable {F : Type} (d : Control F)

def put (a : Private) (z : Toss) : F :=
  d.pilot.symm (z.1,z.2.1,send a.1 z.2.2 a.1.2.2,a.2)

def propose (w : Proposal) (z : Bool) : F :=
  d.colors.symm (if z then .inl w.1 else .inr w.2.1,w.2.2)

lemma send_E (g : Ticket → ℝ) :
    (U Ticket).E g = (U Token).E fun a => onDuty.E fun t => g (send a t a.2.2) := by
  simp only [uniform_prod,onDuty,bias_E,send,if_true,Bool.false_eq_true,if_false,
    Draw.add,Draw.scale,Draw.const]
  simp only [Draw.uniform,Draw.E,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Ticket,Step,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,← mul_sum]
  norm_num
  ring

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Propose both colors in advance and keep only the sampled color visible. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
variable {F : Type} [Fintype F] [Nonempty F] (d : Control F)

lemma pilots : Mix duty (put d) := by
  intro g
  rw [← uniform_equiv d.pilot.symm g,uniform_prod,uniform_prod]
  simp only [uniform_prod (X:=Bool),uniform_prod (X:=Ticket),send_E]
  simp only [put,duty,Draw.product_E]
  simp only [coin,Draw.flip onDuty (U (Fin 128)),Draw.flip (U Bool) (U Token),
    Draw.flip (U Bool) (U (Fin 128))]

lemma colors (g : Fin 25 ⊕ Fin 39 → ℝ) :
    (U (Fin 25 ⊕ Fin 39)).E g =
      (U (Fin 25)).E fun i => (U (Fin 39)).E fun j =>
        shade.E fun z => g (if z then .inl i else .inr j) := by
  simp only [shade,bias_E,Bool.false_eq_true,if_false,if_true,Draw.add,Draw.scale,Draw.const]
  simp only [Draw.uniform,Draw.E,Fintype.sum_sum_type,Fintype.card_sum,Fintype.card_fin,
    ← mul_sum]
  push_cast
  ring

lemma proposals : Mix shade (propose d) := by
  intro g
  rw [← uniform_equiv d.colors.symm g,uniform_prod,colors]
  simp only [propose,uniform_prod]
  exact Draw.cong _ fun _ => Draw.cong _ fun _ => Draw.flip _ _ _

lemma tall : Mix coin (Slot.castBit d.old) := by
  intro g
  rw [← uniform_equiv d.old.flag.symm g,uniform_prod,Draw.flip]
  rfl

abbrev Back := (Private × Private) × (Proposal × Proposal) × (High × High) × (High × High)

abbrev Binary := (Toss × Toss) × Mark × Mark × Mark

abbrev Corners (F : Type) := (F × F) × (F × F) × (F × F) × (F × F)

def coins : Draw Binary :=
  (duty.product duty).product ((shade.product shade).product
    ((coin.product coin).product (coin.product coin)))

def rebuild := duo (duo (put d) (put d)) (duo (duo (propose d) (propose d))
  (duo (duo (Slot.castBit d.old) (Slot.castBit d.old))
    (duo (Slot.castBit d.old) (Slot.castBit d.old))))

theorem panels : Mix coins (rebuild d) :=
  ((pilots d).both (pilots d)).both (((proposals d).both (proposals d)).both
    (((tall d).both (tall d)).both ((tall d).both (tall d))))

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Exact table with both pilot indices fixed before drawing the two pairs of bits. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open Form

def role (k live w c : Bool) :=
  if live then if w then line else if c = k then full else pref else idle

def same (p : Draw Bool) (d : Bool) (g : Bool → Bool → ℝ) :=
  if d then p.E fun i => p.E (g i) else p.E fun i => g i i

def within (i c : Bool) (g : Form → Form → ℝ) :=
  onDuty.E fun u => onDuty.E fun v => same shade i fun w z => same coin c fun r t =>
    g (role false u w r) (role true v z t)

def indexed (i c : Bool) (g : Form → Form → ℝ) :=
  ∑ x, ∑ y, wt x y * (2*(byIndex x y).w i * (2*(byRole x y).w c * g x y))

lemma fair (u : Bool) : coin.w u = 1/2 := by
  simp [coin,Draw.uniform]

set_option maxHeartbeats 3500000 in
theorem modes (i c : Bool) (g : Form → Form → ℝ) : within i c g = indexed i c g := by
  cases i <;> cases c <;>
    simp only [within,indexed,forms,same,role,wt,amt,byIndex,byRole,onDuty,shade,flipL,flipR,
      flipC,idem,bias_E,toss,Bool.true_eq_false,Bool.false_eq_true,if_true,if_false,fair,
      πA,πP,πB,πC,πR,s,l,b,a,f] <;>
    simp only [bias,Bool.false_eq_true,if_false,if_true] <;> ring

lemma from_shared (p : Draw Bool) (i j : Bool) (g : Bool → Bool → ℝ) :
    (p.product p).E (fun z => g (atBit z i) (atBit z j)) = same p (xor i j) g := by
  rw [choose]
  cases i <;> cases j <;> simp [same,choices]

end MIPStar.GapFormal.HalfGap.Paired
end
