import Connes.GapFormal.SlotRates

/-! costfirst.tex. Ordered pair of comparisons with fixed aliases (sec:intermediate). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform
open Connes.Dinur Connes.Dinur.Bridge
open BridgeJoin (event event_nn event_le reject sq_nonnegative)
local notation "N₂" => BridgeJoin.sq

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Dirs" => (U (Bearing F))
local notation "Pts" => (U (V F))
local notation "Pk" => (U (Packet F))
local notation "Pairs" => (U (First.Pair F))
local notation "Wts" => (U (First.Weight F))
local notation "Coin" => (U Bool)

section
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)
variable (i : Side) (g : Fixed F) (z : Situ F) (m n : Mode) (x y : Bearing F)
local notation "any" => (fun _ => true)

/-- Summary of a local answer for one ordering of the two modes. -/
def sideRead (b : Bearing F) :=
  summary r e c i z.1 z.2.1 z.2.2 b.2 m n

/-- Disagreement of the two visible summary readings. -/
def fee :=
  err u (M (display d g.1 g.2.1 z m x)) (N (display d g.1 g.2.2 z n y))
    any any (sideRead r e c i z m n x) (sideRead r e c (!i) z n m y)

/-- Average the ordered disagreement over independent line data. -/
def test := (Dirs).E fun x => (Dirs).E fun y => fee r e c d u M N i g z m n x y

/-- Exchange the two local tapes leaving the common flags fixed. -/
def turn (g : Fixed F) : Fixed F := (g.1,g.2.2,g.2.1)

/-- Identify ideal loss at the reconstructed seed with the ordered comparison. -/
lemma fee_at :
    idealLoss r e c d u M N (build d g z (m,x) (n,y)) = fee r e c d u M N false g z m n x y := by
  unfold idealLoss risk fee
  congr 1
  all_goals
    simp only [build,idealTest,compareAt,chosen,arrange,Equiv.coe_fn_mk,
      common,bit_cast,play_cast,sideRead]
  rfl

/-- Exchanging the players and local choices reverses the ordered test. -/
lemma test_back :
    test r e c d (Decoder.reverse u) N M (!i) (turn g) z n m = test r e c d u M N i g z m n := by
  rw [test,test,Draw.flip]
  refine Draw.cong _ fun x => Draw.cong _ fun y => ?_
  simp only [fee,turn,Bool.not_not,Arc.rev]

/-- The pilot mixture covers all six ordered comparisons on fixed private data. -/
lemma paid_modes :
    six (test r e c d u M N false g z) ≤
    (picks F).E (fun a => (picks F).E fun b => idealLoss r e c d u M N (build d g z a b)) := by
  simp only [picks,Draw.product_E,fee_at]
  refine (retain _ (fun _ _ => Draw.nn _ fun _ => Draw.nn _ fun _ => err_nn ..)).trans_eq ?_
  exact Draw.cong _ fun _ => Draw.flip ..

end

/-! The extracted view uses the same raw measurement at every visible question (sec:intermediate). -/
section
open BridgeHybrid

variable (d : Control F) (i : Side) (h : High × High) (a : Tape F) (M : Raw F ι)

/-- Extract the line, full and prefix measurements from one physical response family. -/
def staff : Arc.View F ι where
  line t x l := M (lineAt d h a t x l)
  full t p w z := group (M (fullAt d i h a t p w z)) chain
  pref t p w j x := group (M (priorAt d i h a t p w j x)) report

variable (u : ι × κ → ℂ) (P : Projectors (Answer F) ι) (Q : Projectors (Answer F) κ)

/-- Comparing scalar triples is equivalent to comparing the scalars. -/
lemma lone (f g : Answer F → F) :
    err u P Q (fun _ => true) (fun _ => true)
      (fun a => singleton (f a)) (fun b => singleton (g b)) =
    event u P Q (fun a b => decide (f a ≠ g b)) := by
  rw [plain]
  congr 1
  funext a b
  exact decide_eq_decide.mpr (not_congr singleton_inj.eq_iff)

/-- Two constant zero summaries have no disagreement. -/
lemma void :
    err u P Q (fun _ => true) (fun _ => true)
      (fun _ => (0 : Triple F)) (fun _ => 0) = 0 := by
  simp [plain,event]

end

/-! The shared point and two independent line parameters in P (sec:intermediate). -/
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)
variable (u : ι × κ → ℂ) (M : Raw F ι) (N : Raw F κ)
variable (i : Side) (g : Fixed F) (z : Situ F) (m n : Mode) (x y : Bearing F)
local notation "any" => (fun _ => true)
open BridgeHybrid

variable (t o : Bool) (p : First.Pair F) (w : First.Weight F)
local notation "A₀" => (staff d i (Prod.fst g) (Prod.fst (Prod.snd g)) M)
local notation "B₀" => (staff d (!i) (Prod.fst g) (Prod.snd (Prod.snd g)) N)

/-- Average the ordered pilot comparison over transcript packets. -/
def trial (m n : Mode) := (Pk).E fun a => test r e c d u M N i g (t,o,p,w,a) m n

/-- Two line modes realize the raw point disagreement. -/
theorem LL :
    trial r e c d u M N i g t o p w .line .line = lines u A₀ B₀ p t := by
  rw [trial,Wire.uniform_prod]
  unfold lines Wide.clash
  refine Draw.cong _ fun z => ?_
  have l (k : Report F) :
      test r e c d u M N i g (t,o,p,w,z,k) .line .line =
      (Dirs).E (fun x => (Dirs).E fun y =>
        event u ((A₀).line t (key t p) (through z x)) ((B₀).line t (key t p) (through z y))
          (fun a b => decide (readAt x.2 a ≠ readAt y.2 b))) := by
    refine Draw.cong _ fun x => Draw.cong _ fun y => ?_
    rw [fee,line_display,line_display]
    exact lone u _ _ (readAt x.2) (readAt y.2)
  simp only [l,Draw.const]

/-- Two full modes compare the initial claims of the chosen transcript types. -/
theorem FF :
    trial r e c d u M N i g t o p w .full .full =
    Arc.cross u ((A₀).full (facing i o) p w) ((B₀).full (facing (!i) o) p w) := by
  refine Draw.cong _ fun a => ?_
  refine Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun x => Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun y => ?_
  rw [fee,full_display d i g.1 g.2.1,full_display d (!i) g.1 g.2.2]
  simp only [staff,plain,event_group]
  exact lone u _ _ (fun j => Arc.init (chain j)) (fun j => Arc.init (chain j))

/-! Realize the ideal A and C marginals with the indicated type. -/

/-- Line against full mode realizes the alignment test when the types match (sec:intermediate). -/
theorem LF :
    trial r e c d u M N i g t o p w .line .full =
    if t = facing (!i) o then anchor u A₀ B₀ r e c p w t else 0 := by
  by_cases k : t = facing (!i) o
  · rw [if_pos k]
    refine Draw.cong _ fun a => Draw.cong _ fun x => ?_
    refine Eq.trans ?_ (Draw.const (Dirs) _)
    refine Draw.cong _ fun y => ?_
    rw [fee,line_display,full_display d (!i),meet]
    simp only [sideRead,plain,summary,staff,← k,ite_true,event_group_right]
    exact lone u _ _ (fun b => payload r e c t p w a.1 (readAt x.2 b))
      (fun b => Arc.last (chain b))
  rw [if_neg k]
  refine Eq.trans ?_ (Draw.const (Pk) 0)
  refine Draw.cong _ fun a => Eq.trans ?_ (Draw.const (Dirs) 0)
  refine Draw.cong _ fun x => Eq.trans ?_ (Draw.const (Dirs) 0)
  refine Draw.cong _ fun y => ?_
  simp only [fee,sideRead,plain,summary,if_neg k]
  simp [event]

/-- Prefix against full mode realizes the uniform stage opening test (sec:intermediate). -/
theorem CF :
    (U Step).E (fun j => trial r e c d u M N i g t o p w (.prior j) .full) =
    prefixCost u A₀ B₀ r p w (facing (!i) o) := by
  unfold prefixCost opened trial
  refine Draw.cong (U Step) fun j => Draw.cong (Pk) fun a => ?_
  refine Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun x => Eq.trans ?_ (Draw.const (Dirs) _)
  refine Draw.cong _ fun y => ?_
  rw [fee,prior_display d i,full_display d (!i)]
  simp only [staff,plain,event_group]
  rfl

/-! Opposite physical orientation, including both full types (sec:intermediate). -/
open Decoder (reverse)
local notation "L₀" => (staff d false (Prod.fst g) (Prod.fst (Prod.snd g)) M)
local notation "R₀" => (staff d true (Prod.fst g) (Prod.snd (Prod.snd g)) N)
local notation "ζ" => (trial r e c d u M N false g t o p w)

/-- Reverse the physical ordering of a trial by swapping tapes and players. -/
lemma trial_swap :
    trial r e c d (reverse u) N M true (turn g) t o p w n m = ζ m n :=
  Draw.cong _ fun _ => test_back r e c d u M N false g _ m n

/-- Full against line realizes alignment in the reversed order. -/
lemma FL :
    ζ .full .line = if t = o then anchor (reverse u) R₀ L₀ r e c p w t else 0 := by
  rw [← trial_swap,LF]
  rfl

/-- Full against prefix realizes the reversed opening test. -/
lemma FC :
    (U Step).E (fun j => ζ .full (.prior j)) =
    prefixCost (reverse u) R₀ L₀ r p w o := by
  simp only [← trial_swap r e c d u M N g]
  exact CF r e c d (reverse u) N M true (turn g) t o p w

/-- Resolve the two possible orderings of the initial transcript comparison. -/
lemma BB :
    ζ .full .full =
    if o then startCost u L₀ R₀ p w else startCost (reverse u) R₀ L₀ p w := by
  cases o
  · rw [← trial_swap,FF]
    rfl
  · rw [FF]
    rfl

/-! Average the two independent type bits after exposing the two pilots (sec:intermediate). -/

/-- Expand the six selected modes for fixed type bits. -/
lemma both_types :
    six ζ = lineRate^2*lines u L₀ R₀ p t+
      lineRate*fullRate*((if t = !o then anchor u L₀ R₀ r e c p w t else 0)+
        (if t = o then anchor (reverse u) R₀ L₀ r e c p w t else 0))+
      fullRate^2*(if o then startCost u L₀ R₀ p w else startCost (reverse u) R₀ L₀ p w)+
      prefixRate*fullRate*(prefixCost u L₀ R₀ r p w (!o)+
        prefixCost (reverse u) R₀ L₀ r p w o) := by
  rw [six,LL,LF,FL,BB,CF,FC]
  rfl

/-- Write the expectation over one fair bit as a half sum. -/
lemma toss (f : Bool → ℝ) : (Coin).E f = (f false+f true)/2 := by
  simp only [Draw.E,Draw.uniform,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat]
  ring

/-- Average the two independent bits to balance the physical orientations. -/
theorem balance :
    (Coin).E (fun t => (Coin).E fun o =>
      six (trial r e c d u M N false g t o p w)) =
    (ordered u L₀ R₀ r e c p w+ordered (reverse u) R₀ L₀ r e c p w)/2 := by
  simp only [toss,both_types,ordered,portion,wP,wA,wB,wC,lines,Arc.clash_rev,
    Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false]
  ring

/-! A lower bound on loss for every projective strategy on the raw prompts (sec:intermediate). -/

/-- Regroup type, address, weight and packet coordinates. -/
def reorder :
    (First.Pair F × First.Weight F) × Bool × Bool × Packet F ≃ Situ F where
  toFun v := (v.2.1,v.2.2.1,v.1.1,v.1.2,v.2.2.2)
  invFun v := ((v.2.2.1,v.2.2.2.1),v.1,v.2.1,v.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Compute the uniform shared data mean in the regrouped order. -/
lemma average (f : Situ F → ℝ) :
    (U (Situ F)).E f =
    ((Pairs).product (Wts)).E (fun a => (Coin).E fun t => (Coin).E fun o =>
      (Pk).E fun z => f (t,o,a.1,a.2,z)) := by
  rw [← Wire.uniform_equiv reorder f,Wire.uniform_prod,Draw.product_E,
    Wire.uniform_prod (X:=First.Pair F) (Y:=First.Weight F)]
  simp only [Wire.uniform_prod (X:=Bool) (Y:=Bool × Packet F),
    Wire.uniform_prod (X:=Bool) (Y:=Packet F)]
  rfl

/-- Bound the ideal cost by the selected comparisons averaged over shared data. -/
theorem joint :
    ideal u L₀ R₀ r e c = (U (Situ F)).E (fun z =>
      six (test r e c d u M N false g z)) := by
  rw [average,ideal]
  refine Draw.cong _ fun a => ?_
  rw [← balance r e c d u M N g a.1 a.2]
  refine Draw.cong _ fun b => Draw.cong _ fun z => ?_
  rw [six_E]
  rfl

/-- Every projective strategy on the visible prompts loses at least one part in 14500. -/
theorem lower (q : Fintype.card F = 2^18) :
    1/14500*N₂ u ≤ GapFormal.loss (game r e c d) M N u := by
  apply remove r e c d u M N q
  rw [seed_E,← Draw.scale]
  conv_lhs => rw [← (U (Fixed F)).const (999/1000*N₂ u)]
  apply Draw.mono
  intro b
  have h := Arc.ideal_gap u (staff d false b.1 b.2.1 M)
    (staff d true b.1 b.2.2 N) r e c q
  rw [joint r e c d u M N b] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Draw.mono _ (fun z => paid_modes r e c d u M N b z)) (by norm_num))

end MIPStar.GapFormal.ScalePrice.First.Slot
