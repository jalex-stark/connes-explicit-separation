import Connes.GapFormal.RollForget

/-! costtranscript.tex. Fixed-vector costs at one exposed transcript (sec:sums). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

section
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real

variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]

section
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]

namespace Rules

variable (s : Rules F G) (j : Step) (z : Wide.V F) (k : Report F)
  (D : Projectors (Chain F) κ) (C : Projectors (Report F) ι)
  (K : Projectors G ι) (Y : Matrix κ ι ℂ)
local notation "D₃" => (HS.coarse D (triple j))
local notation "C₃" => (HS.coarse C (supply s.alphabet (z j) k))
local notation "D₂" => (HS.coarse D (fun a => Prod.fst (triple j a)))
local notation "C₂" => (HS.coarse C (readPair s.alphabet (z j)))

section

/-- Indicator of a correcting edge for the observed adjacent claims. -/
def winEdge (g : G) (a : Chain F) := tag (s.edge g j z (triple j a).1)
/-- Incoming correction charge including the collision allowance. -/
def due (g : G) (a : Chain F) := (s.rate g j+chi)*tag (s.ask g j z (triple j a).1)
/-- Disagreement between the two measurements of the full triple. -/
def price := wrong D₃ C₃ Y
/-- Sequential cost of a correcting edge. -/
def hits := seqCost C₃ K Y (fun g a => tag (s.edge g j z a.1))
/-- Combined sequential charges for the hashed triple and the plain pair. -/
def asks := seqCost C₃ K Y (fun g a => s.rate g j*tag (s.ask g j z a.1)) +
  seqCost C₂ K Y (fun g a => chi*tag (s.ask g j z a))

/-- The hash collision allowance is nonnegative. -/
lemma chi_nn : 0 ≤ chi := by norm_num [chi]
omit [Fintype G] in
/-- The incoming correction charge is nonnegative. -/
lemma due_nn (g : G) (a : Chain F) : 0 ≤ s.due j z g a :=
  mul_nonneg (add_nonneg (s.rate_pos g j) chi_nn) (tag_nn _)
omit [Fintype G] in
/-- The comparison disagreement is nonnegative. -/
lemma price_nn : 0 ≤ s.price j z k D C Y := wrong_nn _ _ _
omit [DecidableEq κ] in
/-- The sequential edge cost is nonnegative. -/
lemma hits_nn : 0 ≤ s.hits j z k C K Y := seq_nn _ _ _ fun _ _ => tag_nn _
omit [DecidableEq κ] in
/-- The two sequential charges are nonnegative. -/
lemma asks_nn : 0 ≤ s.asks j z k C K Y :=
  add_nonneg (seq_nn _ _ _ fun _ _ => mul_nonneg (s.rate_pos _ _) (tag_nn _))
    (seq_nn _ _ _ fun _ _ => mul_nonneg chi_nn (tag_nn _))

/-- Transfer edge cost from the transcript to the sequential comparison. -/
theorem out :
    √(bill D K Y (s.winEdge j z)) ≤ √(s.hits j z k C K Y)+√(s.price j z k D C Y) := by
  have h := front D₃ C₃ K Y (fun g a => s.edge g j z a.1)
  rw [bill_coarse] at h
  exact h

end

/-! Use both readings with one disagreement probability (sec:sums). -/

/-- Uniform squared coefficient for transferring both weighted readings. -/
def slope : ℝ := 2*1840/262144

/-- Bound a weighted indicator by a nonnegative upper bound on its weight. -/
lemma tag_max {r m : ℝ} (p : Prop) (hm : 0 ≤ m) (h : r ≤ m) : r*tag p ≤ m := by
  unfold tag
  split <;> simp [hm,h]

/-- Pay for both readings using one triple disagreement probability. -/
theorem two :
    √(s.asks j z k C K Y) ≤
      √(bill D K Y (s.due j z))+√(slope*s.price j z k D C Y) := by
  let w := fun g (a : Triple F) => s.rate g j*tag (s.ask g j z a.1)
  let v := fun g (a : F × F) => chi*tag (s.ask g j z a)
  have hw : ∀ g a, 0 ≤ w g a := fun _ _ => mul_nonneg (s.rate_pos _ _) (tag_nn _)
  have hv : ∀ g a, 0 ≤ v g a := fun _ _ => mul_nonneg chi_nn (tag_nn _)
  have hm : (0:ℝ) ≤ 1839/262144 := by norm_num
  have p := back D₃ C₃ K Y hm hw
    (fun g a => tag_max _ hm (by unfold rate; split <;> norm_num))
  have q := back D₂ C₂ K Y chi_nn hv (fun g a => tag_max _ chi_nn le_rfl)
  have h := pairTriangle (bill_nn _ _ _ hw) (bill_nn _ _ _ hv)
    (mul_nonneg hm (mul_nonneg (by norm_num) (wrong_nn _ _ _)))
    (mul_nonneg chi_nn (mul_nonneg (by norm_num) (wrong_nn _ _ _))) p q
  rw [bill_coarse,bill_coarse] at h
  refine h.trans (add_le_add (le_of_eq (congrArg Real.sqrt ?_)) (sqrt_le_sqrt ?_))
  · simp only [bill,w,v,due,ask,add_mul,sum_add_distrib]
  · have k₂ : wrong D₂ C₂ Y ≤ wrong D₃ C₃ Y :=
      Stage.forget D C Y (triple j) (supply s.alphabet (z j) k) Prod.fst
    rw [slope,price,chi]
    linarith only [k₂]

/-! Sum over decoder labels after resolving each polynomial hash (sec:sums). -/

omit [DecidableEq κ]
/-- Resolve the sequential edge cost into grouped blocks for each label. -/
lemma hits_eq :
    s.hits j z k C K Y =
    ∑ g, grouped (supply s.alphabet (z j) k) (fun a => s.edge g j z a.1)
      (fun i => Y*C.E i*K.E g) := by
  simpa only [one_mul] using seq_coarse C K Y (supply s.alphabet (z j) k)
    (fun g a => s.edge g j z a.1) (fun _ => 1)

/-- Resolve both incoming charges into their appropriate block groups. -/
lemma asks_eq :
    s.asks j z k C K Y =
    ∑ g, (s.rate g j*grouped (supply s.alphabet (z j) k) (fun a => s.ask g j z a.1)
      (fun i => Y*C.E i*K.E g) +
      chi*grouped (readPair s.alphabet (z j)) (s.ask g j z) (fun i => Y*C.E i*K.E g)) := by
  rw [asks,seq_coarse C K Y (supply s.alphabet (z j) k)
    (fun g a => s.ask g j z a.1) (fun g => s.rate g j),
    seq_coarse C K Y _ (fun g => s.ask g j z) (fun _ => chi),sum_add_distrib]

/-- Bound expected correcting edges by the two charges under fresh sampling. -/
theorem hit (q : Fintype.card F = 2^18) :
    (Par).E (fun t => (Keys).E fun k =>
      s.hits j (Function.update z j t) k C K Y) ≤
    (Par).E (fun t => (Keys).E fun k =>
      s.asks j (Function.update z j t) k C K Y) := by
  simp only [hits_eq,asks_eq,Function.update_self,Draw.sum]
  exact sum_le_sum fun g _ => s.secret g j z (fun i => Y*C.E i*K.E g) q

end Rules
end

/-! One fixed-vector inspection over all unexposed data (sec:sums). -/

namespace Rules
/-- Root cost multiplier for transferring to the prefix and back. -/
def fee := 1+√slope
/-- The combined multiplier is nonnegative. -/
lemma fee_nn : 0 ≤ fee := by unfold fee; positivity

/-- Combine forward transfer, secret comparison and weighted return in expectation. -/
theorem transfer (μ : Draw A) {x y a b e : A → ℝ}
    (hx : ∀ t, 0 ≤ x t) (hy : ∀ t, 0 ≤ y t) (ha : ∀ t, 0 ≤ a t)
    (h : ∀ t, √(e t) ≤ √(a t)+√(x t))
    (k : μ.E a ≤ μ.E b)
    (l : ∀ t, √(b t) ≤ √(y t)+√(slope*x t)) :
    √(μ.E e) ≤ √(μ.E y)+fee*√(μ.E x) := by
  have hs : 0 ≤ slope := by norm_num [slope]
  have w := μ.lift_add l hy (fun t => mul_nonneg hs (hx t))
  rw [μ.scale,sqrt_mul hs] at w
  have t := (μ.lift_add h ha hx).trans (add_le_add_left ((sqrt_le_sqrt k).trans w) _)
  rw [fee,add_mul,one_mul]
  linarith only [t]

end Rules

local notation "Pk" => (Draw.uniform (Packet F))

/-- Refreshing the present challenge preserves the packet distribution. -/
lemma renew (j : Step) (v : Packet F → ℝ) :
    (Pk).E v =
      (Pts).E (fun z => (Par).E fun t => (Keys).E fun k => v (Function.update z j t,k)) := by
  rw [uniform_prod,refresh j (fun z => (Keys).E fun k => v (z,k))]

end

/-! Average the physical comparisons on their common marginal (sec:sums). -/
section
open Connes.Dinur.Bridge

/-- Full transcript measurement indexed by challenge vector and hash key. -/
abbrev Full (F κ : Type) [Fintype F] [Fintype κ] [DecidableEq κ] :=
  Packet F → Projectors (Chain F) κ
/-- Polynomial report measurement indexed only by the stage and preceding challenges. -/
abbrev Prefix (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] :=
  (j : Step) → Past F j → Projectors (Report F) ι

open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
local notation "Pk" => (Draw.uniform (Packet F))
variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

/-- Average a transcript cost over the common challenge and key law. -/
def mean (w : Wide.V F → G → Chain F → ℝ) :=
  (Pk).E fun p => bill (D p) K Y (w p.1)

/-- The average of a nonnegative cost is nonnegative. -/
lemma mean_nn {w : Wide.V F → G → Chain F → ℝ} (h : ∀ z g a, 0 ≤ w z g a) :
    0 ≤ mean D K Y w := (Pk).nn fun _ => bill_nn _ _ _ (h _)

/-- Compare mean transcript costs by their weights. -/
lemma mean_le {u w : Wide.V F → G → Chain F → ℝ} (h : ∀ z g a, u z g a ≤ w z g a) :
    mean D K Y u ≤ mean D K Y w := (Pk).mono fun _ => bill_mono _ _ _ (h _)
namespace Rules
variable (s : Rules F G) (j : Step)

/-- Expected disagreement of the opened triple at a stage. -/
def mismatch := (Pk).E fun p => s.price j p.1 p.2 (D p) (C j (past j p.1)) Y
/-- Sequential correction cost using only the prefix measurement. -/
def caught (p : Packet F) := s.hits j p.1 p.2 (C j (past j p.1)) K Y
/-- Sequential incoming charge using only the prefix measurement. -/
def called (p : Packet F) := s.asks j p.1 p.2 (C j (past j p.1)) K Y

omit [DecidableEq κ] in
/-- Hide the key and resample the current challenge in the prefix comparison. -/
lemma hideKey (q : Fintype.card F = 2^18) :
    (Pk).E (s.caught C K Y j) ≤ (Pk).E (s.called C K Y j) := by
  rw [renew j,renew j]
  refine (Pts).mono fun z => ?_
  simp only [caught,called,past_update]
  exact s.hit j z (C j (past j z)) K Y q

omit [Fintype G] in
/-- The mean opened disagreement is nonnegative. -/
lemma mismatch_nn : 0 ≤ s.mismatch D C Y j :=
  (Pk).nn fun _ => s.price_nn _ _ _ _ _ _

/-- Transfer a single stage edge to its mean incoming charge and disagreement. -/
theorem per_stage (q : Fintype.card F = 2^18) :
    √(mean D K Y (s.winEdge j)) ≤
      √(mean D K Y (s.due j))+fee*√(s.mismatch D C Y j) :=
  transfer (Pk) (fun _ => s.price_nn _ _ _ _ _ _)
    (fun _ => bill_nn _ _ _ (s.due_nn _ _))
    (fun _ => s.hits_nn _ _ _ _ _ _) (fun _ => s.out _ _ _ _ _ _ _)
    (s.hideKey C K Y j q) (fun _ => s.two _ _ _ _ _ _ _)

end Rules

end

/-! The decoder marginal is independent of every challenge (sec:sums). -/
section
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real

variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
local notation "Pk" => (Draw.uniform (Packet F))

variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)
variable (w u : Wide.V F → G → Chain F → ℝ)

/-- The transcript mean distributes over addition. -/
lemma mean_add :
    mean D K Y (fun z g a => w z g a+u z g a) = mean D K Y w+mean D K Y u := by
  simp only [mean,bill,add_mul,sum_add_distrib,Draw.add]

/-- A constant factor pulls outside the transcript mean. -/
lemma mean_mul (x : ℝ) :
    mean D K Y (fun z g a => x*w z g a) = x*mean D K Y w := by
  simp only [mean,bill,mul_assoc,← Finset.mul_sum,Draw.scale]

/-- Exchange the transcript mean and a sum over stages. -/
lemma mean_sum (v : A → Wide.V F → G → Chain F → ℝ) :
    mean D K Y (fun z g a => ∑ j, v j z g a) = ∑ j, mean D K Y (v j) := by
  simp only [mean,bill,Finset.sum_mul,← Draw.sum]
  refine Draw.cong _ fun p => ?_
  rw [sum_comm (f:=fun j g => ∑ a, v j p.1 g a*sqF ((D p).E a*Y*K.E g))]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Sum out the transcript when the weight depends only on challenge and label. -/
lemma mean_bare (b : Wide.V F → G → ℝ) :
    mean D K Y (fun z g _ => b z g) =
    ∑ g, (Pts).E (fun z => b z g)*sqF (Y*K.E g) := by
  simp only [mean,bill,Matrix.mul_assoc,← Finset.mul_sum,resolve_l,Draw.sum,uniform_prod,
    Draw.const,Draw.scale']

namespace Rules
variable (s : Rules F G) (j : Step)

/-- Indicator of the exceptional degree drop. -/
def lost (z : Wide.V F) (g : G) (_ : Chain F) := tag (s.lostHigh g z)
/-- Indicator of a label with excess degree at some stage. -/
def flagged (_ : Wide.V F) (g : G) (_ : Chain F) := tag (s.high g)

/-- Charge the missed degree event to the label marginal. -/
theorem drop_bound : mean D K Y s.lost ≤ 9/1000*mean D K Y s.flagged := by
  unfold lost flagged
  rw [mean_bare D K Y (fun z g => tag (s.lostHigh g z)),
    mean_bare D K Y (fun _ g => tag (s.high g))]
  simp only [Draw.const,Finset.mul_sum,← mul_assoc]
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_right ?_ (sqF_nn _)
  by_cases k : s.high g = true
  · simpa only [tag,if_pos k] using s.rare g
  simpa only [tag,if_neg k] using s.rare g

end Rules

end

/-! Every backward charge is covered by an observed final or edge error (sec:sums). -/
namespace Rules

variable (s : Rules F G) (g : G)

section

/-- Indicator of a wrong node claim for a successful label. -/
def broken (i : Node) (z : Wide.V F) (g : G) (a : Chain F) := tag (s.bad g z a i)
/-- Final error indicator plus the sum of correcting edge indicators. -/
def track (z : Wide.V F) (g : G) (a : Chain F) :=
  s.broken (Fin.last 153) z g a+∑ j, s.winEdge j z g a
/-- Additional charge at the single stage preceding the starting node. -/
def bump (j : Step) (z : Wide.V F) (g : G) (a : Chain F) :=
  if s.start g = j.val+1 then s.flagged z g a else 0

variable (z : Wide.V F) (a : Chain F)

/-- The total indicator cost is nonnegative. -/
lemma track_nn : 0 ≤ s.track z g a :=
  add_nonneg (tag_nn _) (sum_nonneg fun _ _ => tag_nn _)

/-- A detected error contributes at least one unit. -/
lemma stop_track (h : s.stop g z a) : 1 ≤ s.track z g a := by
  rcases h with h|⟨j,h⟩
  · exact le_add_of_le_of_nonneg (show 1 ≤ s.broken (Fin.last 153) z g a by
      rw [broken,tag,if_pos h]) (sum_nonneg fun _ _ => tag_nn _)
  refine le_add_of_nonneg_of_le (tag_nn _) (le_trans ?_
    (single_le_sum (f:=fun j => s.winEdge j z g a) (fun _ _ => tag_nn _) (mem_univ j)))
  change 1 ≤ s.winEdge j z g a
  rw [winEdge,tag,if_pos h]

/-- Cover an event by detection or an exceptional degree drop. -/
lemma insured {p : Prop} (h : p → s.stop g z a ∨ s.lostHigh g z) :
    tag p ≤ s.track z g a+s.lost z g a := by
  rw [tag]
  split
  next k =>
    rcases h k with i|i
    · exact le_add_of_le_of_nonneg (s.stop_track g z a i) (tag_nn _)
    exact le_add_of_nonneg_of_le (s.track_nn g z a) (by rw [lost,tag,if_pos i])
  exact add_nonneg (s.track_nn g z a) (tag_nn _)

/-- The additional charge occurs at most once per flagged label. -/
lemma one_bump : ∑ j, s.bump j z g a ≤ s.flagged z g a := by
  by_cases h : 0 < s.start g
  · obtain ⟨j,_,k⟩ := s.latest g h
    rw [sum_eq_single j]
    · rw [bump,if_pos k]
    · intro i _ n
      have b : s.start g ≠ i.val+1 := fun e => n (Fin.ext (by omega))
      rw [bump,if_neg b]
    · simp
  have l (j : Step) : s.start g ≠ j.val+1 := by omega
  simp only [bump,if_neg (l _),sum_const_zero]
  exact tag_nn _

end

/-! The excess root probability is paid once per label. -/
variable (z : Wide.V F) (a : Chain F)

/-- Bound each incoming charge by the common rate and the possible excess (sec:sums). -/
lemma due_le (j : Step) :
    s.due j z g a ≤ 69/262144*s.track z g a+1771/262144*s.bump j z g a := by
  have n := s.track_nn g z a
  have m : 0 ≤ s.bump j z g a := by
    unfold bump
    split
    · exact tag_nn _
    · exact le_rfl
  unfold due
  by_cases k : s.ask g j z (triple j a).1
  · rw [tag,if_pos k,mul_one,rate,chi]
    have h := s.stop_track g z a (s.cover g z a j k)
    split
    next i =>
      have f : s.high g := by simp [high,k.1,show 0 < s.start g by omega]
      rw [bump,if_pos i,flagged,tag,if_pos f]
      linarith only [h]
    linarith only [h,m]
  rw [tag,if_neg k,mul_zero]
  positivity

/-- Count the excess rate at most once across all stages (sec:sums). -/
theorem paid :
    ∑ j, s.due j z g a ≤ 10557/262144*s.track z g a+1771/262144*s.flagged z g a := by
  have h := sum_le_sum (s:=univ) fun j _ => s.due_le g z a j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
  refine h.trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (s.one_bump g z a) (by norm_num)))
  norm_num
  ring

end Rules

/-! Integrated costs and feedback on the common vector (sec:sums). -/
section
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real

variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
local notation "Pk" => (Draw.uniform (Packet F))

variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

namespace Rules

variable (s : Rules F G) (j : Step)

/-- Expected total of terminal and correcting edge costs. -/
def base := mean D K Y s.track
/-- Mean error of the initial claim. -/
def firstError := mean D K Y (s.broken 0)
/-- Mean error of the terminal claim. -/
def finalError := mean D K Y (s.broken (Fin.last 153))

/-- The total expected cost is nonnegative. -/
lemma base_nn : 0 ≤ s.base D K Y := mean_nn _ _ _ fun z g a => s.track_nn g z a
/-- Initial claim error is nonnegative. -/
lemma first_nn : 0 ≤ s.firstError D K Y := mean_nn _ _ _ fun _ _ _ => tag_nn _
/-- Terminal claim error is nonnegative. -/
lemma final_nn : 0 ≤ s.finalError D K Y := mean_nn _ _ _ fun _ _ _ => tag_nn _

/-- Separate terminal error from the sum of stage errors. -/
lemma base_eq :
    s.base D K Y = s.finalError D K Y+∑ j, mean D K Y (s.winEdge j) := by
  unfold base finalError track
  rw [mean_add,mean_sum D K Y (s.winEdge)]

/-- The total cost covers the flagged labels up to the degree drop allowance. -/
theorem flags :
    991/1000*mean D K Y s.flagged ≤ s.base D K Y := by
  have h := mean_le D K Y (u:=s.flagged) (w:=fun z g a => s.track z g a+s.lost z g a)
    (fun z g a => s.insured g z a (s.cover_high g z a))
  rw [mean_add] at h
  unfold base
  linarith only [h,s.drop_bound D K Y]

/-- The total cost covers initial error up to the degree drop allowance. -/
theorem start_le :
    991/1000*s.firstError D K Y ≤ s.base D K Y := by
  have h := mean_le D K Y (u:=s.broken 0) (w:=fun z g a => s.track z g a+s.lost z g a)
    (fun z g a => s.insured g z a (s.cover_first g z a))
  rw [mean_add] at h
  unfold firstError
  change mean D K Y (s.broken 0) ≤ s.base D K Y + _ at h
  linarith only [h,s.drop_bound D K Y,s.flags D K Y]

/-- Bound all charges fed back into the stage estimates by a fraction of total cost. -/
theorem loop_le :
    ∑ j, mean D K Y (s.due j) ≤ (218/1000)^2*s.base D K Y := by
  have h := mean_le D K Y (u:=fun z g a => ∑ j, s.due j z g a)
    (w:=fun z g a => 10557/262144*s.track z g a+1771/262144*s.flagged z g a)
    (fun z g a => s.paid g z a)
  rw [mean_sum D K Y s.due,mean_add,mean_mul,mean_mul] at h
  change _ ≤ 10557/262144*s.base D K Y+_ at h
  linarith only [h,s.flags D K Y,s.base_nn D K Y]

end Rules
end

/-! costtranscript.tex eq:transcript. Fixed-state square coefficients rounded upward. -/
section
open Real

namespace Rules

/-- Bound the total squared transfer coefficient over 153 stages by 192. -/
lemma fee_bound : fee^2*153 ≤ 192 := by
  have h : √slope ≤ 119/1000 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num [slope]⟩
  have v := pow_le_pow_left₀ fee_nn (show fee ≤ 1119/1000 by unfold fee; linarith) 2
  linarith only [v]

/-- Solve the scalar correction inequality with the rounded comparison price. -/
lemma roll_up {x y u i : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u)
    (hi : 991/1000*i ≤ u+x)
    (h : √x ≤ √(192*y)+√((218/1000)^2*(u+x))) :
    i ≤ 5/3*(u+192*y) := by
  have k := pairTriangle hu (show 0 ≤ 192*y by positivity) (le_refl (0:ℝ))
    (show 0 ≤ (218/1000)^2*(u+x) by positivity)
    (show √u ≤ √u+√(0:ℝ) by simp) h
  rw [zero_add,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 218/1000)] at k
  have b : 782/1000*√(u+x) ≤ √(u+192*y) := by linarith only [k]
  have e := pow_le_pow_left₀ (by positivity) b 2
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at e
  linarith only [e,hi,hu,hy]

/-- Sum the root estimates using the uniform average over stages. -/
theorem sum_stages (e d c : Step → ℝ)
    (hd : ∀ j, 0 ≤ d j) (hc : ∀ j, 0 ≤ c j) (h : ∀ j, √(e j) ≤ √(d j)+fee*√(c j)) :
    √(∑ j, e j) ≤ √(192*(Draw.uniform Step).E c)+√(∑ j, d j) := by
  have l := Signal.sum_triangle (h:=e) hd (g:=fun j => fee^2*c j)
    (fun j => mul_nonneg (sq_nonneg _) (hc j)) fun j => by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq fee_nn]
      exact (sqrt_le_iff.mp (h j)).2
  rw [← Finset.mul_sum,add_comm] at l
  refine l.trans (add_le_add_left (sqrt_le_sqrt ?_) _)
  simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← Finset.mul_sum,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [fee_bound]) (sum_nonneg fun _ _ => hc _)

end Rules
end

/-! costtranscript.tex prop:correction. All 153 inspections on a fixed state. -/
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real

variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
local notation "Pk" => (Draw.uniform (Packet F))

variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)

namespace Rules

variable (s : Rules F G) (j : Step)

/-- Mean disagreement at a uniformly chosen stage (prop:correction). -/
def openError := (Draw.uniform Step).E (s.mismatch D C Y)

omit [Fintype G] in
/-- The average opened disagreement is nonnegative (prop:correction). -/
lemma open_nn : 0 ≤ s.openError D C Y :=
  Draw.nn _ (s.mismatch_nn D C Y)

/-- eq:transcript for the first compression, with upward rounding in both squared costs. -/
theorem correction (q : Fintype.card F = 2^18) :
    s.firstError D K Y ≤ 5/3*(s.finalError D K Y+192*s.openError D C Y) := by
  have a := s.start_le D K Y
  have b := s.loop_le D K Y
  rw [s.base_eq] at a b
  refine roll_up (sum_nonneg fun j _ => mean_nn _ _ _ fun _ _ _ => tag_nn _)
    (s.open_nn D C Y) (s.final_nn D K Y) a ?_
  have h := sum_stages (fun j => mean D K Y (s.winEdge j))
    (fun j => mean D K Y (s.due j)) (s.mismatch D C Y)
    (fun j => mean_nn _ _ _ (s.due_nn j)) (s.mismatch_nn D C Y)
    (fun j => s.per_stage D C K Y j q)
  exact h.trans (add_le_add_right (sqrt_le_sqrt b) _)

end Rules

end MIPStar.GapFormal.ScalePrice.First.Stage
