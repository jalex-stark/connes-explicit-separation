import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching

/-! One aligned transfer from the moving full reading to its prefix. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
variable (s : Rules F G) (j : Step) (z : Wide.V F) (k : Stage.Report F)
    (D : Projectors (Chain F) κ) (C : Projectors (Stage.Report F) ι)
    (K : Projectors G ι) (Y Z V X : Matrix κ ι ℂ)
local notation "D₃" => (HS.coarse D (triple j))
local notation "C₃" => (HS.coarse C (supply s.alphabet (z j) k))
open Rules (tag_max chi_nn)

lemma to_frame (L : Projectors A κ) (p : G → A → Prop) :
    Stage.bill L K V (fun g a => Stage.tag (p g a)) =
      HS.frame L V (fun a => BridgeWalsh.select K (fun g => decide (p g a))) := by
  rw [Stage.bill,sum_comm]
  simp only [HS.frame,resolve_selected,Stage.tag,ite_mul,one_mul,zero_mul,decide_eq_true_eq]

lemma pay_out {x : ℝ} (f : ForwardAt D₃ C₃ Y Z V x) :
    √(Stage.bill D K V (s.winEdge j z)) ≤ √(s.hits j z k C K Y)+√(1.6*x) := by
  let b := fun g (a : Triple F) => s.edge g j z a.1
  let R := fun a => BridgeWalsh.select K (fun g => decide (b g a))
  obtain ⟨Q,hq,hc,he⟩ := f.push
  have h := forward_frame D₃ C₃ Y (R:=R) (fun _ => choose_orth _ _) V hq hc
  have e := bill_coarse D K V (triple j) (fun g a => Stage.tag (b g a))
  rw [to_frame] at e
  refine (congrArg Real.sqrt e.symm).le.trans ?_
  refine h.trans (add_le_add (sqrt_le_sqrt ?_) (sqrt_le_sqrt he))
  rw [Rules.hits,seqCost,sum_comm]
  refine sum_le_sum fun a _ => ?_
  have m := proj_left (orth D₃ a) (Y*(C₃).E a*R a)
  simpa only [← Matrix.mul_assoc,R,b,resolve_selected,Stage.tag,ite_mul,one_mul,zero_mul,
    decide_eq_true_eq] using m

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Lipschitz bounds for both return charges, with a common disagreement. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
variable (s : Rules F G) (j : Step) (z : Wide.V F) (k : Stage.Report F)
    (D : Projectors (Chain F) κ) (C : Projectors (Stage.Report F) ι)
    (K : Projectors G ι) (Y Z V X : Matrix κ ι ℂ)
local notation "D₃" => (HS.coarse D (triple j))
local notation "C₃" => (HS.coarse C (supply s.alphabet (z j) k))
local notation "C₂" => (HS.coarse C (readPair s.alphabet (z j)))
open Rules (tag_max chi_nn)

def δ : ℝ := 1840/262144

lemma δ_nn : 0 ≤ δ := by norm_num [δ]

omit [DecidableEq κ] in
lemma move_both :
    √(s.asks j z k C K Y) ≤ √(s.asks j z k C K Z)+√(δ*sqF (Z-Y)) := by
  let w := fun g (a : Triple F) => s.rate g j*Stage.tag (s.ask g j z a.1)
  let v := fun g (a : F × F) => Stage.chi*Stage.tag (s.ask g j z a)
  have hw : ∀ g a, 0 ≤ w g a := fun _ _ => mul_nonneg (s.rate_pos _ _) (tag_nn _)
  have hv : ∀ g a, 0 ≤ v g a := fun _ _ => mul_nonneg chi_nn (tag_nn _)
  have hm : (0:ℝ) ≤ 1839/262144 := by norm_num
  have p := seq_move C₃ K Y Z hm hw
    (fun g a => tag_max _ hm (by unfold Rules.rate; split <;> norm_num))
  have q := seq_move C₂ K Y Z chi_nn hv (fun g a => tag_max _ chi_nn le_rfl)
  have h := pairTriangle (seq_nn _ _ _ hw) (seq_nn _ _ _ hv)
    (mul_nonneg hm (sqF_nn _)) (mul_nonneg chi_nn (sqF_nn _)) p q
  rw [← add_mul,show 1839/262144 + Stage.chi = δ by norm_num [Stage.chi,δ]] at h
  exact h

lemma due_move :
    √(Stage.bill D K Z (s.due j z)) ≤ √(Stage.bill D K X (s.due j z))+√(δ*sqF (Z-X)) := by
  have h := bill_move D K Z X δ_nn (s.due_nn j z)
    (fun _ _ => tag_max _ δ_nn (by unfold Rules.rate Stage.chi δ; split <;> norm_num))
  rw [HS.diff X Z,HS.dot_sym X,add_comm (sqF X),← HS.diff Z X] at h
  exact h

lemma triple_return {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a+b+c ≤ x) :
    √(Rules.slope*a)+√(δ*b)+√(δ*c) ≤ 2*√(δ*x) := by
  have hs : Rules.slope = 2*δ := by norm_num [Rules.slope,δ]
  have e := mul_le_mul_of_nonneg_left h δ_nn
  have d := δ_nn
  rw [hs]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (mul_nonneg d (by linarith))]
  nlinarith only [e,sq_sqrt (show 0 ≤ 2*δ*a by positivity),
    sq_sqrt (mul_nonneg d hb),sq_sqrt (mul_nonneg d hc),
    sq_nonneg (√(2*δ*a)-2*√(δ*b)),sq_nonneg (√(2*δ*a)-2*√(δ*c)),
    sq_nonneg (√(δ*b)-√(δ*c))]

lemma pay_back {x : ℝ} (f : ForwardAt D₃ C₃ Y Z V x) :
    √(s.asks j z k C K Y) ≤
      √(Stage.bill D K X (s.due j z))+√(δ*sqF (V-X))+2*√(δ*x) := by
  have h := triple_return (s.price_nn j z k D C Z) (sqF_nn _) (sqF_nn _) f.plain
  linarith only [move_both s j z k C K Y Z,s.two j z k D C K Z,h,
    due_move s j z D K Z V,due_move s j z D K V X]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Average the two moves with no dependence on the secret hash key. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "pts" => Draw.uniform (Wide.V F)
local notation "pkts" => Draw.uniform (Packet F)
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
variable (s : Rules F G) (D : Full F κ) (C : Prefix F ι)
    (K : Projectors G ι) (X : Matrix κ ι ℂ) (V : Packet F → Matrix κ ι ℂ)
    (Y : (j : Step) → Past F j → Matrix κ ι ℂ) (Z : Step → Packet F → Matrix κ ι ℂ)
    (x : Step → Packet F → ℝ)
local notation "Cj" j:arg p:arg => C j (past j (p).1)
local notation "Yj" j:arg p:arg => Y j (past j (p).1)

/-- A common set of full, prefix and comparison states over all stages. -/
def Walk :=
  ∀ j p, ForwardAt (HS.coarse (D p) (triple j))
    (HS.coarse (Cj j p) (supply s.alphabet (p.1 j) p.2))
    (Yj j p) (Z j p) (V p) (x j p)

def edge (j : Step) := (pkts).E fun p => Stage.bill (D p) K (V p) (s.winEdge j p.1)

def movement := (pkts).E fun p => sqF (V p-X)

def rawHits (j : Step) (p : Packet F) := s.hits j p.1 p.2 (Cj j p) K (Yj j p)

def rawAsks (j : Step) (p : Packet F) := s.asks j p.1 p.2 (Cj j p) K (Yj j p)

omit [DecidableEq κ] in
theorem new_key (q : Fintype.card F = 2^18) (j : Step) :
    (pkts).E (rawHits s C K Y j) ≤ (pkts).E (rawAsks s C K Y j) := by
  rw [renew j,renew j]
  refine (pts).mono fun z => ?_
  simp only [rawHits,rawAsks,past_update]
  exact s.hit j z (C j (past j z)) K (Y j (past j z)) q

omit [DecidableEq ι] [DecidableEq κ] in
lemma movement_nn : 0 ≤ movement X V := (pkts).nn fun _ => sqF_nn _

theorem travel (q : Fintype.card F = 2^18) (hx : ∀ j p, 0 ≤ x j p)
    (h : Walk s D C V Y Z x) (j : Step) :
    √(edge s D K V j) ≤
      √(mean D K X (s.due j))+√(δ*movement X V)+(√1.6+2*√δ)*√((pkts).E (x j)) := by
  have v := Arc.lift3 (pkts) (x:=fun p => Stage.bill (D p) K X (s.due j p.1))
    (y:=fun p => δ*sqF (V p-X)) (z:=fun p => 4*δ*x j p) (w:=rawAsks s C K Y j)
    (fun _ => bill_nn _ _ _ (s.due_nn _ _)) (fun _ => mul_nonneg δ_nn (sqF_nn _))
    (fun p => mul_nonneg (mul_nonneg (by norm_num) δ_nn) (hx j p)) (fun p => by
      dsimp only
      rw [mul_assoc,sqrt_mul (show (0:ℝ) ≤ 4 by norm_num),show √(4:ℝ) = 2 by norm_num]
      exact pay_back s j p.1 p.2 (D p) (Cj j p) K (Yj j p) (Z j p) (V p) X (h j p))
  have u := (pkts).lift_add (u:=rawHits s C K Y j) (v:=fun p => 1.6*x j p)
    (f:=fun p => Stage.bill (D p) K (V p) (s.winEdge j p.1))
    (fun p => pay_out s j p.1 p.2 (D p) (Cj j p) K (Yj j p) (Z j p) (V p) (h j p))
    (fun _ => s.hits_nn _ _ _ _ _ _) (fun p => mul_nonneg (by norm_num) (hx j p))
  have a := u.trans (add_le_add_left ((sqrt_le_sqrt (new_key s C K Y q j)).trans v) _)
  simp only [Draw.scale,sqrt_mul (show (0:ℝ) ≤ 1.6 by norm_num),
    show (4:ℝ)*δ = 2^2*δ by norm_num,mul_assoc,sqrt_mul (sq_nonneg _),
    sqrt_sq (show (0:ℝ) ≤ 2 by norm_num),sqrt_mul δ_nn] at a
  unfold mean edge movement
  rw [sqrt_mul δ_nn]
  linarith only [a]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! sec:reed. Cap the correcting edges at one before shifting the full vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
namespace Rules
variable (s : Rules F G) (g : G)
variable (z : Wide.V F) (a : Chain F)

/-- Pay once even if several correcting edges occur. -/
def alert (z : Wide.V F) (g : G) (a : Chain F) := tag (s.stop g z a)

def turned (z : Wide.V F) (g : G) (a : Chain F) :=
  tag (∃ j, s.edge g j z (triple j a).1)

lemma covered {p : Prop} (h : p → s.stop g z a ∨ s.lostHigh g z) :
    tag p ≤ s.alert z g a+s.lost z g a := by
  rw [tag]
  split
  next k =>
    rcases h k with i|i
    · exact le_add_of_le_of_nonneg (by rw [alert,tag,if_pos i]) (tag_nn _)
    exact le_add_of_nonneg_of_le (tag_nn _) (by rw [lost,tag,if_pos i])
  exact add_nonneg (tag_nn _) (tag_nn _)

lemma split_alert :
    s.alert z g a ≤ s.broken (Fin.last 153) z g a + s.turned z g a := by
  unfold alert stop broken turned tag
  split_ifs <;> first | norm_num1; done | tauto

lemma turns : s.turned z g a ≤ ∑ j, s.winEdge j z g a := by
  rw [turned,tag]
  split
  next h =>
    obtain ⟨j,h⟩ := h
    refine le_trans ?_ (single_le_sum (f:=fun j => s.winEdge j z g a)
      (fun _ _ => tag_nn _) (mem_univ j))
    change 1 ≤ s.winEdge j z g a
    rw [winEdge,tag,if_pos h]
  exact sum_nonneg fun _ _ => tag_nn _

/-- Bound each incoming charge by the common rate and the possible excess (sec:sums). -/
lemma alert_due (j : Step) :
    s.due j z g a ≤ 69/262144*s.alert z g a+1771/262144*s.bump j z g a := by
  have n : 0 ≤ s.alert z g a := tag_nn _
  have m : 0 ≤ s.bump j z g a := by
    unfold bump
    split
    · exact tag_nn _
    · exact le_rfl
  unfold due
  by_cases k : s.ask g j z (triple j a).1
  · rw [tag,if_pos k,mul_one,rate,chi]
    have h : 1 ≤ s.alert z g a := by rw [alert,tag,if_pos (s.cover g z a j k)]
    split
    next i =>
      have f : s.high g := by simp [high,k.1,show 0 < s.start g by omega]
      rw [bump,if_pos i,flagged,tag,if_pos f]
      linarith only [h]
    linarith only [h,m]
  rw [tag,if_neg k,mul_zero]
  positivity

/-- Count the excess rate at most once across all stages (sec:sums). -/
theorem alert_paid :
    ∑ j, s.due j z g a ≤ 10557/262144*s.alert z g a+1771/262144*s.flagged z g a := by
  have h := sum_le_sum (s:=univ) fun j _ => s.alert_due g z a j
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h
  refine h.trans (add_le_add (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (s.one_bump g z a) (by norm_num)))
  norm_num
  ring

end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
end

/-! costtranscript.tex. Integrated costs and feedback on the common vector. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G]
  (D : Full F κ) (C : Prefix F ι) (K : Projectors G ι) (Y : Matrix κ ι ℂ)
namespace Rules
variable (s : Rules F G) (j : Step)

def cap := mean D K Y s.alert

lemma cap_nn : 0 ≤ s.cap D K Y := mean_nn _ _ _ fun _ _ _ => tag_nn _

lemma cap_le : s.cap D K Y ≤ s.finalError D K Y+mean D K Y s.turned := by
  rw [finalError,← mean_add]
  exact mean_le _ _ _ fun z g a => s.split_alert g z a

/-- The total cost covers the flagged labels up to the degree drop allowance (sec:sums). -/
theorem cap_flags :
    991/1000*mean D K Y s.flagged ≤ s.cap D K Y := by
  have h := mean_le D K Y (u:=s.flagged) (w:=fun z g a => s.alert z g a+s.lost z g a)
    (fun z g a => s.covered g z a (s.cover_high g z a))
  rw [mean_add] at h
  unfold cap
  linarith only [h,s.drop_bound D K Y]

/-- The total cost covers initial error up to the degree drop allowance (sec:sums). -/
theorem cap_start :
    991/1000*s.firstError D K Y ≤ s.cap D K Y := by
  have h := mean_le D K Y (u:=s.broken 0) (w:=fun z g a => s.alert z g a+s.lost z g a)
    (fun z g a => s.covered g z a (s.cover_first g z a))
  rw [mean_add] at h
  unfold firstError
  change mean D K Y (s.broken 0) ≤ s.cap D K Y + _ at h
  linarith only [h,s.drop_bound D K Y,s.cap_flags D K Y]

/-- Bound all charges fed back into the stage estimates by a fraction of total cost (sec:sums). -/
theorem cap_loop :
    ∑ j, mean D K Y (s.due j) ≤ (218/1000)^2*s.cap D K Y := by
  have h := mean_le D K Y (u:=fun z g a => ∑ j, s.due j z g a)
    (w:=fun z g a => 10557/262144*s.alert z g a+1771/262144*s.flagged z g a)
    (fun z g a => s.alert_paid g z a)
  rw [mean_sum D K Y s.due,mean_add,mean_mul,mean_mul] at h
  change _ ≤ 10557/262144*s.cap D K Y+_ at h
  linarith only [h,s.cap_flags D K Y,s.cap_nn D K Y]

end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
end

/-! 
Use the union of correcting edges on the common vector and then shift to the full reading. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
variable (s : Rules F G) (D : Full F κ) (C : Prefix F ι)
    (K : Projectors G ι) (X : Matrix κ ι ℂ) (V : Packet F → Matrix κ ι ℂ)
    (Y : (j : Step) → Past F j → Matrix κ ι ℂ) (Z : Step → Packet F → Matrix κ ι ℂ)
    (x : Step → Packet F → ℝ)
local notation "Cj" j:arg p:arg => C j (past j (p).1)
local notation "Yj" j:arg p:arg => Y j (past j (p).1)

lemma at_packet (p : Packet F) :
    Stage.bill (D p) K (V p) (s.turned p.1) ≤
      ∑ j, Stage.bill (D p) K (V p) (s.winEdge j p.1) := by
  refine (bill_mono _ _ _ (fun g a => s.turns g p.1 a)).trans_eq ?_
  simp only [Stage.bill,Finset.sum_mul]
  rw [sum_comm (f:=fun j g => ∑ a, s.winEdge j p.1 g a*sqF ((D p).E a*V p*K.E g))]
  exact sum_congr rfl fun _ _ => sum_comm

lemma single_shift :
    √(mean D K X s.turned) ≤ √(∑ j, edge s D K V j)+√(movement X V) := by
  unfold edge mean movement
  rw [← Draw.sum]
  refine Draw.lift_add _ ?_ (fun _ => sum_nonneg fun _ _ => bill_nn _ _ _
    fun _ _ => tag_nn _) (fun _ => sqF_nn _)
  intro p
  have h := bill_move (D p) K X (V p) (w:=s.turned p.1) (m:=1)
    (by norm_num) (fun _ _ => tag_nn _) (fun _ _ => by unfold Rules.turned Stage.tag
                                                       split <;> norm_num)
  rw [one_mul] at h
  exact h.trans (add_le_add_left (sqrt_le_sqrt (at_packet s D K V p)) _)

end MIPStar.GapFormal.HalfGap.Paired
end

/-! All 153 stages, charging a common movement and an averaged comparison. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]

def cm : ℝ := √1.6+2*√δ

lemma cm_nn : 0 ≤ cm := by unfold cm; positivity

lemma fee_num : cm^2*153 ≤ 17.73^2 := by
  have h : cm ≤ 1.4329 := by
    unfold cm
    linarith only [show √1.6 ≤ 1.265 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩,
      show √δ ≤ 0.0838 from sqrt_le_iff.mpr ⟨by norm_num,by norm_num [δ]⟩]
  linarith only [pow_le_pow_left₀ cm_nn h 2]

lemma sum_three (e d c : Step → ℝ) (f : ℝ)
    (hd : ∀ j, 0 ≤ d j) (hc : ∀ j, 0 ≤ c j) (hf : 0 ≤ f)
    (h : ∀ j, √(e j) ≤ √(d j)+√(δ*f)+cm*√(c j)) :
    √(∑ j, e j) ≤ √(∑ j, d j)+1.04*√f+17.73*√((Draw.uniform Step).E c) := by
  have l := Signal.sum_triangle (h:=e) (f:=fun j => (√(d j)+√(δ*f))^2)
    (g:=fun j => cm^2*c j) (fun _ => sq_nonneg _)
    (fun j => mul_nonneg (sq_nonneg _) (hc j)) fun j => by
      rw [sqrt_mul (sq_nonneg _),sqrt_sq cm_nn,sqrt_sq (by positivity)]
      exact (sqrt_le_iff.mp (h j)).2
  have v := Signal.sum_triangle (h:=fun j => (√(d j)+√(δ*f))^2)
    hd (g:=fun _ => δ*f) (fun _ => mul_nonneg δ_nn hf) fun _ => le_rfl
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at v
  rw [← Finset.mul_sum] at l
  refine l.trans (add_le_add (v.trans (add_le_add_right ?_ _)) ?_)
  · rw [← sqrt_sq (show (0:ℝ) ≤ 1.04 by norm_num),← sqrt_mul (sq_nonneg _),← mul_assoc]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by norm_num [δ]) hf)
  · rw [← sqrt_sq (show (0:ℝ) ≤ 17.73 by norm_num),← sqrt_mul (sq_nonneg _)]
    simp only [Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,← Finset.mul_sum,
      ← mul_assoc]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith only [fee_num])
      (sum_nonneg fun _ _ => hc _))

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Close the prefix feedback loop and round the two movement coefficients. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open ScalePrice ScalePrice.First ScalePrice.First.Stage
open Finset SumTest
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "pkts" => Draw.uniform (Packet F)
open HS Matrix Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgePath Real
variable {ι κ A B P : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype P]
variable [DecidableEq ι] [DecidableEq κ] [Fintype G] [Fintype L]
variable (s : Rules F G) (D : Full F κ) (C : Prefix F ι)
    (K : Projectors G ι) (X : Matrix κ ι ℂ) (V : Packet F → Matrix κ ι ℂ)
    (Y : (j : Step) → Past F j → Matrix κ ι ℂ) (Z : Step → Packet F → Matrix κ ι ℂ)
    (x : Step → Packet F → ℝ)
local notation "Cj" j:arg p:arg => C j (past j (p).1)
local notation "Yj" j:arg p:arg => Y j (past j (p).1)

def meanWatch := (Draw.uniform Step).E (fun j => (pkts).E (x j))

theorem steps (q : Fintype.card F = 2^18) (hx : ∀ j p, 0 ≤ x j p)
    (h : Walk s D C V Y Z x) :
    s.firstError D K X ≤ 5/3*(s.finalError D K X+
      (17.73*√(meanWatch x)+2.04*√(movement X V))^2) := by
  let z := 17.73*√(meanWatch x)+2.04*√(movement X V)
  have hz : 0 ≤ z := by unfold z; positivity
  have u := s.cap_le D K X
  have v := sum_three (edge s D K V) (fun j => mean D K X (s.due j))
    (fun j => (pkts).E (x j)) (movement X V)
    (fun _ => mean_nn _ _ _ (s.due_nn _)) (fun j => Draw.nn _ (hx j)) (movement_nn X V)
    (travel s D C K X V Y Z x q hx h)
  have d := sqrt_le_sqrt ((s.cap_loop D K X).trans
    (mul_le_mul_of_nonneg_left u (sq_nonneg _)))
  have k : √(mean D K X s.turned) ≤
      √(192*(z^2/192))+√((218/1000)^2*(s.finalError D K X+mean D K X s.turned)) := by
    rw [show 192*(z^2/192) = z^2 by ring,sqrt_sq hz]
    unfold z meanWatch
    linarith only [d,v,single_shift s D K X V]
  have a := Rules.roll_up (y:=z^2/192) (mean_nn D K X (w:=s.turned) fun _ _ _ => tag_nn _)
    (by positivity) (s.final_nn D K X) ((s.cap_start D K X).trans u) k
  rwa [show 192*(z^2/192) = z^2 by ring] at a

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The price of a first-stage claim against the actual two physical windows. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
local notation "pkts" => U (Packet F)
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open HS Matrix
variable (M : Window F X) (N : Window F Y)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "Sᵣ" => transposeExposure S
local notation "D₀" => Arc.View.full (N.view S.Q) t p w
local notation "C₀" => Arc.View.pref (M.view S.P) t p w
local notation "R₀" q:arg => rules r e c t p w q
local notation "pt" => First.payload r e c t p w
variable (P : Projectors (Outcome F) ι)

theorem redemption (q : Fintype.card F = 2^18) (sep : Separate S) :
    Arc.start ξ P D₀ (Arc.target r e c p w t) ≤
      5/3*((pkts).E (Arc.atEnd ξ P D₀ pt)+
        (17.73*√(atC S M N t p w r)+2.04*√(atF Sᵣ N t p w (reverse ξ)))^2) := by
  let y := fun j z => M.head t p w j z
  let b := N.book t p w
  let x := fun j (z : Packet F) => watch S (y j (past j z.1)) (b z)
    (supply r.sym (z.1 j) z.2 ∘ Slot.report) (triple j ∘ Slot.chain)
  let U₁ := fun j z => (rect (S.u (y j z)))ᵀ
  let Z₁ := fun j (z : Packet F) => (rect (S.z (y j (past j z.1)) (b z)))ᵀ
  let V₁ := fun z => (rect (S.v (b z)))ᵀ
  let C := fun j z => flipped (C₀ j z)
  have h : Walk (R₀ q) D₀ C V₁ U₁ Z₁ x := by
    intro j z
    have g := forward_data S (y j (past j z.1)) (b z)
      (supply r.sym (z.1 j) z.2 ∘ Slot.report) (triple j ∘ Slot.chain) sep
    unfold Function.comp at g
    rw [← HS.grouped _ Slot.chain (triple j),
      ← HS.report_eq _ Slot.report (supply r.sym (z.1 j) z.2)] at g
    exact g
  have f := steps (R₀ q) D₀ C (flipped P) (rect ξ)ᵀ V₁ U₁ Z₁ x q
    (fun _ _ => watch_nn ..) h
  have k : movement (rect ξ)ᵀ V₁ = atF Sᵣ N t p w (reverse ξ) := by
    refine Draw.cong _ fun z => ?_
    simp only [V₁,← Matrix.transpose_sub,transpose_sq,← rect_sub,rect_sq]
    exact (reversed (S.v (b z)-ξ)).symm
  rw [k,Rules.firstError,Rules.finalError,Arc.claim_eq,Arc.claim_eq] at f
  have i (z : V F) : (R₀ q).y z 0 = Arc.target r e c p w t := by
    funext l
    simp only [rules,truth,Arc.target,Stage.initial,First.total]
    exact sum_congr rfl fun x _ => congrArg (polyH r e c t p w l)
      (show Stage.grid r.sym x = First.grid r x by funext i; rfl)
  have a (z : V F) : (R₀ q).y z (Fin.last 153) =
      fun l => First.payload r e c t p w z (First.read l z) := by
    funext l
    simp only [rules,truth,ScalePrice.First.Stage.terminal,polyH]
  simp only [Arc.claim,i,a] at f
  exact f

end MIPStar.GapFormal.HalfGap.Paired
end

/-! All remaining changes of vector in the first trial. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
local notation "pkts" => U (Packet F)
local notation "dirs" => U (Arc.Bearing F)
local notation "pts" => U (V F)
variable {X Y ι κ I : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X Y (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open HS Matrix
variable (M : Window F X) (N : Window F Y)
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (t : Bool) (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "A₀" => Arc.View.line (M.view S.P) t (Arc.key t p)
local notation "D₀" => Arc.View.full (N.view S.Q) t p w
local notation "D₁" => Arc.View.full (M.view S.P) t p w
local notation "R₀" q:arg => rules r e c t p w q
local notation "pt" => First.payload r e c t p w
open BridgeHybrid

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma through_full :
    √(Arc.cross ξ D₁ ((N.view S.Q).full (!t) p w)) ≤
      √(2*atB S M N t p w)+√(atF S M t p w ξ) := by
  simp only [Arc.cross,Arc.plain,Window.view,event_group,atB,atF,← Draw.scale]
  exact Draw.lift_add _ (fun _ => pay_local ..)
    (fun _ => mul_nonneg (by norm_num) (watch_nn ..)) (fun _ => sq_nonnegative _)

lemma through_line :
    √(Arc.align ξ A₀ D₀ pt) ≤
      √(2*atA S M N t p w r e c)+√(atL S M t ξ (Arc.key t p)) := by
  let d := (pkts).product (dirs)
  have m := d.lift_add
    (fun z => pay_local S (M.ray t (Arc.key t p) (through z.1.1 z.2)) (N.book t p w z.1)
      ξ (fun i => First.payload r e c t p w z.1.1 (readAt z.2.2 i)) (Arc.last ∘ Slot.chain))
    (fun _ => mul_nonneg (by norm_num) (watch_nn ..)) (fun _ => sq_nonnegative _)
  simp only [d,Draw.product_E,Draw.scale] at m
  unfold Arc.align Arc.meet
  simp only [Arc.plain,Window.view,event_group_right,atA]
  refine m.trans (add_le_add_right (le_of_eq (congrArg Real.sqrt ?_)) _)
  rw [uniform_prod]
  simp only [Draw.const]
  rfl
variable (P : Projectors (Outcome F) ι) (u v : ι × κ → ℂ)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma miss_change (Q : Projectors (Outcome F) κ) :
    √(Arc.miss u P) ≤ √(Arc.miss v P)+√(N₂ (v-u)) := by
  rw [Arc.miss,Arc.miss,left_event P Q,left_event P Q]
  exact event_move ..

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma pred_change (R : Arc.Line F κ) :
    √(Arc.predict u P R) ≤ √(Arc.predict v P R)+√(N₂ (v-u)) := by
  unfold Arc.predict Arc.see Arc.err
  conv_rhs => rhs; arg 1; rw [← (pts).const (N₂ (v-u))]
  refine Draw.lift_add _ ?_ (fun _ => Draw.nn _ fun _ => event_nn ..)
    (fun _ => sq_nonnegative _)
  intro x
  conv_rhs => rhs; arg 1; rw [← (dirs).const (N₂ (v-u))]
  exact Draw.lift_add _ (fun _ => event_move ..) (fun _ => event_nn ..)
    (fun _ => sq_nonnegative _)

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma clash_change (R : Arc.Line F ι) (T : Arc.Line F κ) :
    √(Wide.clash u R T) ≤ √(Wide.clash v R T)+√(N₂ (v-u)) := by
  have h := ((pts).product ((dirs).product (dirs))).lift_add
    (fun z => event_move u v (R (through z.1 z.2.1)) (T (through z.1 z.2.2))
      (fun a b => decide (readAt z.2.1.2 a ≠ readAt z.2.2.2 b)))
    (fun _ => event_nn ..) (fun _ => sq_nonnegative _)
  simpa only [Draw.product_E,Draw.const] using h

end MIPStar.GapFormal.HalfGap.Paired
end
