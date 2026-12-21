import Connes.GapFormal.ArcPair

/-! costfirst.tex. Recover an ordinary strategy at both independent old addresses (sec:intermediate). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Arc
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open HS Matrix Finset Real Decoder
open scoped Kronecker MatrixOrder ComplexOrder Classical
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

variable {F G L A B T U ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

section
open Stage

variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)
open Wide (V Answer Lines through readAt Outcome)

section
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
open BridgeHybrid

variable (u : ι × κ → ℂ)
  (P : Addr F → Projectors (Outcome F) ι) (Q : Addr F → Projectors (Outcome F) κ)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Addresses" => (Draw.uniform (Addr F))
set_option maxRecDepth 4096

omit [CharP F 2] in
/-- Average the original game over two independent uniform addresses. -/
lemma pair_avg (v : Addr F → Addr F → ℝ) :
    avg (original e) v = (Pairs).E (fun p => v p.1 p.2) := by
  have h : Power.Free (original e) := Power.uniform _
  unfold Power.Free at h
  rw [Wire.uniform_prod]
  simp only [avg,h,Draw.E,Finset.mul_sum,mul_assoc]

/-- Rejection cost of the recovered records at a fixed pair of addresses. -/
def outdated (p : First.Pair F) := event u (P p.1) (Q p.2) (old r e p)

/-- Apply the original finite-value bound to the recovered strategy. -/
theorem old_gap (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤ (Pairs).E (outdated r e u P Q) := by
  have ht : (original e).total ≠ 0 := by
    unfold original Power.powered Power.game
    rw [free_total]
    norm_num
  have h := common_loss (original e) ht (δ:=999/1000)
    (Power.Seed.margin (First.address e) q)
    (fun x => group (P x) (recover r e)) (fun y => group (Q y) (recover r e)) u
  simpa only [GapFormal.loss,pair_avg,event_group,outdated,old] using h

end

/-! Measurements at the visible prompts and the four ideal one-slot costs (sec:intermediate). -/
section

/-- Family of physical measurements for line, full and prefix prompts. -/
structure View (F ι : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] where
  line : Bool → Addr F → Line F ι
  full : Bool → First.Pair F → First.Weight F → Full F ι
  pref : Bool → First.Pair F → First.Weight F → Prefix F ι

/-- Decoded label measurements indexed by role and address. -/
abbrev Guess (F ι : Type) [Field F] [Fintype F] [Fintype ι] [DecidableEq ι] :=
  Bool → Addr F → Projectors (Outcome F) ι

/-- Select the old address for one of the two roles. -/
def key (d : Bool) (p : First.Pair F) := if d then p.2 else p.1
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Point disagreement of the line measurements at a selected address. -/
def lines (d : Bool) := Wide.clash u (M.line d (key d p)) (N.line d (key d p))
/-- Alignment error between the line payload and full transcript. -/
def anchor (d : Bool) :=
  align u (M.line d (key d p)) (N.full d p w) (payload r e c d p w)
/-- Opening error against a prefix polynomial. -/
def prefixCost (d : Bool) := opened u (M.pref d p w) (N.full d p w) r.sym
/-- Initial discrepancy between the two transcript measurements. -/
def startCost := cross u (M.full true p w) (N.full false p w)

/-- Prediction error between a decoded label and an opposite line. -/
def inferred (d : Bool) := predict u (P d (key d p)) (N.line d (key d p))
/-- Failure of the selected decoder measurement. -/
def failureCost (d : Bool) := miss u (P d (key d p))

/-- One-sided cost including decoder failure and the transcript comparisons. -/
def partialCost (d : Bool) :=
  failureCost u P p d+7*inferred u N P p d+11*lines u M N p d+
    21*anchor u M N r e c p w d+656*prefixCost u M N r p w d

/-- Combine the two partial costs and the initial comparison. -/
def firstCharge :=
  partialCost u M N P r e c p w false+
    partialCost (reverse u) N M Q r e c p w true+100*startCost u M N p w

end

/-! Old loss at one physical orientation of the two addresses (sec:intermediate). -/
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Data" => (Draw.product (Pairs) (Wts))

/-- One orientation's price of the line, endpoint and opening comparisons. -/
def onSite (d : Bool) := ledger u (P d (key d p)) (M.line d (key d p))
  (N.line d (key d p)) (N.full d p w) (payload r e c d p w) (M.pref d p w) r.sym

/-- Charge the two-sided target disagreement to the two oriented prices and initial clash. -/
lemma paid (q : Fintype.card F = 2^18) :
    err u (P false p.1) (Q true p.2) Option.isSome Option.isSome
      (target r e c p w false) (target r e c p w true) ≤
    99/100*(onSite u M N P r e c p w false+
      onSite (reverse u) N M Q r e c p w true+100*startCost u M N p w) := by
  refine (both u (P false p.1) (Q true p.2) (M.full true p w) (N.full false p w)
    _ _).trans (mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add ?_ ?_) _)
    (by norm_num))
  · exact on_side u (P false p.1) (M.line false p.1) (N.line false p.1)
      (N.full false p w) (M.pref false p w) r e c p w q false
  · exact on_side (reverse u) (Q true p.2) (N.line true p.2) (M.line true p.2)
      (M.full true p w) (N.pref true p w) r e c p w q true

/-- Use the original game gap to bound the mean cost at one physical orientation. -/
theorem orientation (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤
      (Data).E fun z => firstCharge u M N P Q r e c z.1 z.2 := by
  rw [Draw.product_E]
  refine (old_gap r e u (P false) (Q true) q).trans (Draw.mono _ fun x => ?_)
  have h := at_pair u (P false x.1) (Q true x.2) r e c x q
    _ (fun w => paid u M N P Q r e c x w q)
  refine h.trans_eq ?_
  change _ = (Wts).E fun w => firstCharge u M N P Q r e c x w
  have eq (w : First.Weight F) :
      firstCharge u M N P Q r e c x w =
        miss u (P false x.1)+miss (reverse u) (Q true x.2)+
        (onSite u M N P r e c x w false+
        onSite (reverse u) N M Q r e c x w true+100*startCost u M N x w) := by
    simp only [firstCharge,partialCost,onSite,ledger,failureCost,inferred,lines,
      anchor,prefixCost,key,ite_true,Bool.false_eq_true,ite_false]
    ring
  simp only [eq,Draw.add,Draw.const]

end

/-! Normalize both physical orders using actual pilot probabilities (sec:intermediate). -/
section

/-- Probability of a line pilot. -/
def lineRate : ℝ := 730/2048
/-- Probability of a full transcript pilot. -/
def fullRate : ℝ := 425/2048
/-- Combined probability of the prefix pilots. -/
def prefixRate : ℝ := 459/2048
/-- Probability of the unused pilot. -/
def passRate : ℝ := 434/2048
/-- Weight of one line comparison. -/
def wP := lineRate^2/2
/-- Weight of one line against full transcript comparison. -/
def wA := lineRate*fullRate/2
/-- Weight of the full and prefix comparison. -/
def wC := fullRate*prefixRate
/-- Weight of the two full transcripts. -/
def wB := fullRate^2

/-- Cover the combined directed costs at the actual pilot probabilities. -/
lemma costs {x y a b p i j : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (h : (x+y)/2+11*p ≤ 911*p) :
    (x+11*p+21*a+656*i)+(y+11*p+21*b+656*j) ≤
      14400*((wP*p+wA*a+wC*i)+(wP*p+wA*b+wC*j)) := by
  unfold wP wA wC lineRate fullRate prefixRate
  linarith only [hp,ha,hb,hi,hj,h]

open Stage
variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)

open Wide (V Answer Lines through readAt Outcome)
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Data" => (Draw.product (Pairs) (Wts))

/-- Weighted contribution of a single selected role. -/
def portion (d : Bool) :=
  wP*lines u M N p d+wA*anchor u M N r e c p w d+wC*prefixCost u M N r p w d

/-- Total weighted comparison for one physical ordering. -/
def ordered :=
  portion u M N r e c p w false+portion u M N r e c p w true+wB*startCost u M N p w

/-- Average the two physical orders over address pairs and weights. -/
def ideal := (Data).E fun x => (ordered u M N r e c x.1 x.2+
  ordered (reverse u) N M r e c x.1 x.2)/2

/-- Require the decoder and prediction prices to be paid by line disagreement. -/
def Covers : Prop := ∀ (d : Bool) (x : Addr F),
  let t := Wide.clash u (M.line d x) (N.line d x)
  let f := (miss u (P d x)+miss (reverse u) (Q d x))/2
  let a := (predict u (P d x) (N.line d x)+predict (reverse u) (Q d x) (M.line d x))/2
  f+7*a+11*t ≤ 911*t

/-- Bound both oriented partial costs by their contributions to the pilot mixture. -/
theorem account (h : Covers u M N P Q) (d : Bool) :
    partialCost u M N P r e c p w d+partialCost (reverse u) N M Q r e c p w d ≤
    14400*(portion u M N r e c p w d+portion (reverse u) N M r e c p w d) := by
  simp only [partialCost,portion,lines,clash_rev]
  refine costs (clash_nn ..) (align_nn ..) (align_nn ..) (opened_nn ..) (opened_nn ..) ?_
  simp only [failureCost,inferred]
  have k := h d (key d p)
  dsimp only at k
  linarith only [k]

end

/-! Spend both orientations before the final average (sec:intermediate). -/
section
open Stage

variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)
open Wide (V Answer Lines through readAt Outcome)

variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)
local notation "Pairs" => (Draw.uniform (First.Pair F))
local notation "Data" => (Draw.product (Pairs) (Wts))

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- The full transcript comparison weight covers its coefficient. -/
lemma charge_b :
    100*startCost u M N p w ≤ 14400*(wB*startCost u M N p w) := by
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [wB,fullRate]) (cross_nn ..)

/-- Balance the two one-sided charges across physical orientations. -/
lemma balanced (h : Covers u M N P Q) :
    firstCharge u M N P Q r e c p w+firstCharge (reverse u) N M Q P r e c p w ≤
      14400*(ordered u M N r e c p w+ordered (reverse u) N M r e c p w) := by
  have l : reverse (reverse u) = u := rfl
  rw [firstCharge,firstCharge,l,ordered,ordered]
  linarith only [account u M N P Q r e c p w h false,account u M N P Q r e c p w h true,
    charge_b u M N p w,charge_b (reverse u) N M p w]

/-- Lower bound the ideal average comparison cost using the old game gap. -/
theorem covered (h : Covers u M N P Q) (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤ 14400*ideal u M N r e c := by
  have a := orientation u M N P Q r e c q
  have b := orientation (reverse u) N M Q P r e c q
  rw [reversed] at b
  have k := (Data).mono fun z => balanced u M N P Q r e c z.1 z.2 h
  rw [Draw.add,Draw.scale] at k
  unfold ideal
  conv_rhs => rhs; simp only [div_eq_mul_inv,Draw.scale']
  linarith only [a,b,k]

end

/-! Enlarge the original players without altering a single cell (sec:intermediate). -/
section
open Enlarge

variable [Fintype L] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (l : Dilation L ι ι) (r' : Dilation L κ κ)
  (u : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)

/-- Regard a projective measurement as complete on its current space. -/
def fullLens : Lens A ι where
  toProjectors := P
  cut := 1
  hermitian := conjTranspose_one
  twice := Matrix.one_mul _
  commute _ := by rw [Matrix.one_mul,Matrix.mul_one]

/-- Extend a projective measurement along the fixed isometry. -/
def grow := (extend l (Classical.arbitrary A) (fullLens P)).toProjectors

/-- Compressing an extended outcome recovers its original projector. -/
lemma compress (a : A) : l.Wᴴ*(grow l P).E a*l.W = P.E a :=
  compressed _ _ _ a

/-- Enlarging both sides preserves every comparison event. -/
lemma same_event (b : A → B → Bool) :
    event (Enlarge.vec l r' u) (grow l P) (grow r' Q) b = event u P Q b := by
  simp only [event,Enlarge.vec,pair_factor,compress]

/-- Restricted disagreement costs are unchanged by enlargement. -/
lemma same_err {J : Type} [DecidableEq J]
    (s : A → Bool) (t : B → Bool) (f : A → J) (g : B → J) :
    err (Enlarge.vec l r' u) (grow l P) (grow r' Q) s t f g = err u P Q s t f g :=
  same_event ..

/-- Reversal and enlargement commute after exchanging the isometries. -/
lemma reverse_vec : reverse (Enlarge.vec l r' u) = Enlarge.vec r' l (reverse u) := by
  funext i
  unfold reverse Enlarge.vec Matrix.mulVec dotProduct
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun j => ?_
  rcases j with ⟨j,k⟩
  simp [kroneckerMap_apply,mul_comm]

end

/-! Extend every measurement on the same fixed inclusion (sec:intermediate). -/
open Stage

variable [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Dirs" => (Draw.uniform (Wide.V F × F))
local notation "Pk" => (Draw.uniform (Packet F))
local notation "Steps" => (Draw.uniform Step)
local notation "Wts" => (Draw.uniform (First.Weight F))
local notation "ok" => (fun _ => true)
open Wide (V Answer Lines through readAt Outcome)

section
open Enlarge

variable (l : Dilation (Outcome F) ι ι) (r' : Dilation (Outcome F) κ κ)

section
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- Extend all prompt measurements along one common inclusion. -/
def View.grow : View F (Fin l.n) where
  line d x z := Arc.grow l (M.line d x z)
  full d p w z := Arc.grow l (M.full d p w z)
  pref d p w j z := Arc.grow l (M.pref d p w j z)

/-- Extend each line measurement on a fixed larger space. -/
abbrev wideLine (R : Line F ι) : Line F (Fin l.n) := fun z => grow l (R z)

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- The raw line discrepancy is invariant under enlargement. -/
lemma clash_grow (R : Line F ι) (S : Line F κ) :
    Wide.clash (Enlarge.vec l r' u) (wideLine l R) (wideLine r' S) = Wide.clash u R S := by
  simp only [Wide.clash,wideLine,same_event]

/-- Each oriented pilot cost is invariant under enlargement. -/
lemma ordered_grow :
    ordered (Enlarge.vec l r' u) (M.grow l) (N.grow r') r e c p w =
    ordered u M N r e c p w := by
  simp only [ordered,portion,lines,anchor,prefixCost,startCost,align,opened,
    cross,Wide.clash,View.grow,same_err,same_event]
  unfold meet
  simp only [same_err]

/-- The mean ideal cost is unchanged on the enlarged spaces. -/
lemma ideal_grow :
    ideal (Enlarge.vec l r' u) (M.grow l) (N.grow r') r e c =
    ideal u M N r e c := by
  simp only [ideal,reverse_vec,ordered_grow]

end

/-! Dilation preserves active disagreement and decoder failure. -/
variable (u : ι × κ → ℂ) (M : Line F ι) (N : Line F κ)
  {m : POVM (Outcome F) ι} {n : POVM (Outcome F) κ}
  {P : Projectors (Outcome F) (Fin l.n)} {Q : Projectors (Outcome F) (Fin r'.n)}
  (hp : Pull l m P) (hq : Pull r' n Q)

section

include hp in
/-- Dilation of the decoder preserves active prediction error (sec:intermediate). -/
lemma predict_grow :
    predict (Enlarge.vec l r' u) P (wideLine r' N) = Wide.predict u N m := by
  apply Draw.cong
  intro x
  apply Draw.cong
  intro d
  simp only [see,err,event,Fintype.sum_option,Stack.disagree,Option.isSome_none,
    Option.isSome_some,Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,
    sum_const_zero,zero_add,decide_eq_true_eq,Enlarge.vec,wideLine,pair_factor,compress]
  simp only [show ∀ i, l.Wᴴ*P.E i*l.W = m.E i from hp,read,label,Option.getD_some]

include hp hq in
/-- The two projective failure costs recover the original mean decoder failure
(sec:intermediate). -/
lemma miss_grow :
    (miss (Enlarge.vec l r' u) P+miss (reverse (Enlarge.vec l r' u)) Q)/2 =
      Enlarge.fail m n Option.isSome u := by
  rw [← miss_reverse _ P Q]
  exact Enlarge.fail_eq Option.isSome u hp hq

end

/-! Invoke the raw decoder at every address on common enlarged spaces. -/

include hp hq in
/-- The two decoder bounds suffice for the pilot comparison after dilation (sec:intermediate). -/
lemma suffice (h : Enlarge.fail m n Option.isSome u ≤ 2*21^2*Wide.clash u M N)
    (k : (1-4/1000)*√(Wide.active u M N m n) ≤ √(2*Wide.clash u M N) +
      4/1000*√(Enlarge.fail m n Option.isSome u)) :
    let v := Enlarge.vec l r' u
    (miss v P+miss (reverse v) Q)/2+
      7*((predict v P (wideLine r' N)+predict (reverse v) Q (wideLine l M))/2)+
      11*Wide.clash v (wideLine l M) (wideLine r' N) ≤
    911*Wide.clash v (wideLine l M) (wideLine r' N) := by
  dsimp only
  rw [miss_grow l r' u hp hq,clash_grow,predict_grow l r' u N hp,reverse_vec,
    predict_grow r' l _ M hq]
  exact pilot_tariff (clash_nn ..) h k

/-- Find projective decoder measurements satisfying the required comparison bound
(sec:intermediate). -/
lemma found (q : Fintype.card F = 2^18) :
    ∃ (P : Projectors (Outcome F) (Fin l.n)) (Q : Projectors (Outcome F) (Fin r'.n)),
      let v := Enlarge.vec l r' u
      (miss v P+miss (reverse v) Q)/2+
        7*((predict v P (wideLine r' N)+predict (reverse v) Q (wideLine l M))/2)+
        11*Wide.clash v (wideLine l M) (wideLine r' N) ≤
      911*Wide.clash v (wideLine l M) (wideLine r' N) := by
  obtain ⟨m,n,k⟩ := Wide.decode M N q
  obtain ⟨P,hp⟩ := Enlarge.realize l m
  obtain ⟨Q,hq⟩ := Enlarge.realize r' n
  exact ⟨P,Q,suffice l r' u M N hp hq (k u).1 (k u).2⟩

end

/-! costfirst.tex sec:intermediate. Ideal one-slot gap without decoder assumptions. -/
variable (u : ι × κ → ℂ) (M : View F ι) (N : View F κ) (P : Guess F ι) (Q : Guess F κ)
variable [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (p : First.Pair F) (w : First.Weight F)

/-- First gap before deleting the rank exceptions, for arbitrary local players
(sec:intermediate). -/
theorem ideal_gap (q : Fintype.card F = 2^18) :
    999/1000*N₂ u ≤ 14400*ideal u M N r e c := by
  obtain ⟨l⟩ := BridgePVM.dilation (Outcome F) ι ι
  obtain ⟨l'⟩ := BridgePVM.dilation (Outcome F) κ κ
  choose P Q k using fun d x => found l l' u (M.line d x) (N.line d x) q
  have h : Covers (Enlarge.vec l l' u) (M.grow l) (N.grow l') P Q := k
  have a := covered _ _ _ _ _ r e c h q
  rwa [Enlarge.len,ideal_grow] at a

end MIPStar.GapFormal.ScalePrice.First.Arc
