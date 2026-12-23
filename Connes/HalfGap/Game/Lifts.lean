import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.IndexedLaw
import Connes.HalfGap.Game.LinePayment
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Six
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Surcharge
import Connes.HalfGap.Game.TestImage
import Connes.HalfGap.Game.Unused
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.RawStop
import Connes.HalfGap.Lemmas.SlopeSecantE
import Connes.HalfGap.Lemmas.WideCoarse

/-! The old loss and all physical costs survive the common isometry. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal Image Connes.Dinur Connes.Dinur.Bridge
open ScalePrice ScalePrice.Decoder Connes.Dinur.BridgeJoin
open Finset Real
open scoped Classical Kronecker MatrixOrder
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
open First hiding line
open First.Stage
open First.Slot (Mode Side Geo High)
open Wide (V Answer Lines through readAt Outcome)
open ScalePrice.Wire (uniform_equiv uniform_prod)
variable {F : Type} [Field F] [Fintype F]
variable {X ι κ I : Type} [Fintype X] [Nonempty X]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {G : Game X X (Answer F) (Answer F)} (S : Exposure G rates ι κ)
open Enlarge BridgePath
variable (l₁ : Dilation (Outcome F) ι ι) (l₂ : Dilation (Outcome F) κ κ)
    (M N : Window F X) (t : Bool) (a : First.Addr F)
    (p : First.Pair F) (w : First.Weight F) (ξ : ι × κ → ℂ)
local notation "Sᵣ" => transposeExposure S
local notation "top" => Classical.arbitrary (Answer F)
local notation "T₁" => bigger l₁ l₂ top S
local notation "T₂" => transposeExposure T₁
local notation "embed" => Enlarge.vec l₁ l₂

lemma watch_grow {J : Type} [DecidableEq J] (x y : X) (f g : Answer F → J) :
    watch T₁ x y f g = watch S x y f g :=
  congrArg (·+S.D x y) (masses l₁ l₂ top S x y (S.z x y) (fun i j => decide (f i ≠ g j)))

lemma L_grow : atL T₁ M t (embed ξ) a = atL S M t ξ a := by
  simp only [atL,bigger,Enlarge.diff,len]

lemma R_grow : atL T₂ M t (reverse (embed ξ)) a = atL Sᵣ M t (reverse ξ) a := by
  have e (u : ι × κ → ℂ) :
      N₂ (reverse (embed u)-reverse (embed ξ)) = N₂ (reverse u-reverse ξ) := by
    rw [Arc.reverse_vec,Arc.reverse_vec,Enlarge.diff,len]
  simp only [atL,transposeExposure,bigger,e]

lemma P_grow : atP T₁ M N t a = atP S M N t a := by
  simp only [atP,watch_grow]

theorem offers (d : DecoderBound F) (q : Fintype.card F = 2^18) :
    ∃ P Q, Offer T₁ M N (embed ξ) P Q := by
  choose P Q h using fun t a => supply_decoders S l₁ l₂ M N t a d q
  refine ⟨P,Q,fun t a => ⟨embed (centerP S M N t a),?_,?_⟩⟩
  · rw [P_grow,left_line,right_line]
    exact h t a
  · rw [Enlarge.diff,len,L_grow,R_grow]
    exact centered S M N t a ξ
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)

lemma tests_grow : tests T₁ M N r e c t p w = tests S M N r e c t p w := by
  simp only [tests,atP,atA,atC,atB,back,watch_grow]

omit [CharP F 2] [Algebra (ZMod 2) F] in
lemma offsets_grow :
    offsets T₁ M N t p w (embed ξ) = offsets S M N t p w ξ := by
  rw [offsets,offsets,L_grow,R_grow]
  have e (u : ι × κ → ℂ) :
      N₂ (reverse (embed u)-reverse (embed ξ)) = N₂ (reverse u-reverse ξ) := by
    rw [Arc.reverse_vec,Arc.reverse_vec,Enlarge.diff,len]
  simp only [atF,transposeExposure,bigger,e,Enlarge.diff,len]

theorem quoted (q : Fintype.card F = 2^18) (d : DecoderBound F) (sep : Separate S) :
    Quote S M N r e c ξ := by
  obtain ⟨l⟩ := BridgePVM.dilation (Outcome F) ι ι
  obtain ⟨l'⟩ := BridgePVM.dilation (Outcome F) κ κ
  obtain ⟨P,Q,h⟩ := offers S l l' M N ξ d q
  have k := total_quote _ M N r e c _ P Q q (prices l l' top S sep) h
  simpa only [Quote,len,tests_grow,offsets_grow] using k

end MIPStar.GapFormal.HalfGap.Paired
end

set_option maxRecDepth 4096

/-! The physical comparisons have their stated prices. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
open ScalePrice.First.Arc (err err_nn)
open Signal (Separate)
open Image (Penalty Exposure)
open Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgeJoin (event event_nn event_le reject)
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {price : I → Penalty} (S : Exposure (Feed.game r e c d (Feed.law d)) price ι κ)
open ScalePrice.Decoder (reverse reversed)
open ScalePrice.Wide (readAt)
variable (z : Context F) (a : Branch) (t : Bool) (ξ : ι × κ → ℂ)
local notation "δ₁" => displayL d z a
local notation "δ₂" => displayR d z a
local notation "T₀" => bill r e c d S
local notation "Sᵣ" => transposeExposure S
local notation "pkts" => U (Packet F)
local notation "allData" => Draw.product (U (Pair F)) (U (Weight F))

lemma local_view (x y : Mark) (m n : Form) (u v : Bool) (h : Scene F) :
    see r e c d T₀ z (m,x) (n,y) u v h =
      T₀ (go d false z m x (used m (u,v)) h) (go d true z n y (used n (u,v)) h)
        (pairTest r e c u v h.1 h.2.1.2 h.2.2.2
          (stageM h.2.1.1.2 m) (stageM h.2.2.1.2 n)) :=
  congrArg₂ (fun s t => T₀ s t _) (part d false z m x (u,v) h) (part d true z n y (u,v) h)

lemma compare_slot (x y : Prompt F) (f g : Answer F → F) :
    T₀ x y (fun a => Slot.singleton (f a),fun a => Slot.singleton (g a)) =
      watch S x y f g :=
  congrArg (· + S.D x y) (Slot.lone (S.z x y) (S.P x).toProjectors (S.Q y).toProjectors f g)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma full_left (m : Mark) (h : Scene F) :
    go d false z full m t h = fullAt d z false m t h.1.1 h.1.2.1 h.1.2.2 :=
  full_prompt d z false m t h

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma full_right (m : Mark) (h : Scene F) :
    go d true z full m t h = fullAt d z true m (!t) h.1.1 h.1.2.1 h.1.2.2 := by
  simpa only [Slot.facing,if_true,Bool.not_not] using full_prompt d z true m (!t) h

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma pref_left (m : Mark) (h : Scene F) :
    go d false z pref m t h =
      prefixAt d z false m (!t) h.1.1 h.1.2.1 h.2.1.1.2 (past h.2.1.1.2 h.1.2.2.1) := by
  simpa only [Slot.facing,if_true,Bool.not_not,Bool.not_false,atBit,
    Bool.false_eq_true,if_false] using prior_prompt d z false m (!t) h

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma pref_right (m : Mark) (h : Scene F) :
    go d true z pref m t h =
      prefixAt d z true m t h.1.1 h.1.2.1 h.2.2.1.2 (past h.2.2.1.2 h.1.2.2.1) :=
  prior_prompt d z true m t h

lemma discard {I : Type} [Fintype I] {p : Draw I} {f : I → ℝ} {r : ℝ}
    (h : ∀ x, f x = r) : p.E f = r :=
  (p.cong (g:=fun _ => r) h).trans (p.const _)

lemma billedP :
    P r e c d T₀ z a t =
      (allData).E fun j => atP S δ₁ δ₂ t (Arc.key t j.1) := by
  rw [P,sectionCost,zoom]
  refine Draw.cong _ fun j => ?_
  rw [uniform_prod]
  refine Draw.cong _ fun h => discard fun v => discard fun i =>
    Draw.cong _ fun x => discard fun k => Draw.cong _ fun y => ?_
  simp only [local_view,used,if_true,line_prompt,pairTest,stageM]
  exact compare_slot r e c d S _ _ (readAt x.2) (readAt y.2)

lemma billedB :
    B r e c d T₀ z a t =
      (allData).E fun j => atB S δ₁ δ₂ t j.1 j.2 := by
  rw [B,sectionCost,zoom]
  refine Draw.cong _ fun j => Draw.cong _ fun h => discard fun i =>
    discard fun x => discard fun k => discard fun y => ?_
  simp only [local_view,used,reduceCtorEq,if_false,full_left,full_right]
  exact compare_slot r e c d S _ _ (Arc.init ∘ Slot.chain) (Arc.init ∘ Slot.chain)

lemma billedLA :
    LA r e c d T₀ z a t = (allData).E fun j => atA S δ₁ δ₂ t j.1 j.2 r e c := by
  rw [LA,sectionCost,zoom]
  refine Draw.cong _ fun j => Draw.cong _ fun h => discard fun i =>
    Draw.cong _ fun x => discard fun k => discard fun y => ?_
  simp only [local_view,used,reduceCtorEq,if_false,if_true,full_right,line_prompt,pairTest,
    stageM,Bool.not_not]
  have tmp := compare_slot r e c d S ((δ₁).ray t (Arc.key t j.1) (through h.1 x))
    ((δ₂).book t j.1 j.2 h) (fun b => ScalePrice.First.payload r e c t j.1 j.2 h.1 (readAt x.2 b))
    (Arc.last ∘ Slot.chain)
  cases t <;> exact tmp

lemma billedRA :
    RA r e c d T₀ z a t = (allData).E fun j => atA Sᵣ δ₂ δ₁ t j.1 j.2 r e c := by
  rw [RA,sectionCost,zoom]
  refine Draw.cong _ fun j => Draw.cong _ fun h => discard fun i =>
    discard fun x => discard fun k => Draw.cong _ fun y => ?_
  rw [back]
  simp only [local_view,used,reduceCtorEq,if_false,if_true,full_left,line_prompt,pairTest,
    stageM]
  have tmp := compare_slot r e c d S ((δ₁).book t j.1 j.2 h)
    ((δ₂).ray t (Arc.key t j.1) (through h.1 y)) (Arc.last ∘ Slot.chain)
    (fun b => ScalePrice.First.payload r e c t j.1 j.2 h.1 (readAt y.2 b))
  cases t <;> exact tmp

lemma billedLC :
    LC r e c d T₀ z a t = (allData).E fun j => atC S δ₁ δ₂ t j.1 j.2 r := by
  rw [LC,sectionCost,zoom]
  refine Draw.cong _ fun j => ?_
  rw [atC,Draw.flip (pkts)]
  refine Draw.cong _ fun i => Draw.cong _ fun h => discard fun x =>
    discard fun k => discard fun y => ?_
  simp only [local_view,used,reduceCtorEq,if_false,pref_left,full_right,Bool.not_not]
  rfl

lemma billedRC :
    RC r e c d T₀ z a t = (allData).E fun j => atC Sᵣ δ₂ δ₁ t j.1 j.2 r := by
  rw [RC,sectionCost,zoom]
  refine Draw.cong _ fun j => ?_
  rw [atC,Draw.flip (U Step)]
  refine Draw.cong _ fun h => discard fun i => discard fun x =>
    Draw.cong _ fun k => discard fun y => ?_
  rw [back]
  simp only [local_view,used,reduceCtorEq,if_false,pref_right,full_left]
  rfl

lemma billed :
    tariff r e c d T₀ z a t = (allData).E fun j => tests S δ₁ δ₂ r e c t j.1 j.2 := by
  simp only [tariff,billedP,billedLA,billedRA,billedLC,billedRC,billedB,tests,
    div_eq_mul_inv,Draw.scale',Draw.add,Draw.scale]

end MIPStar.GapFormal.HalfGap.Paired
end

/-! The single-window estimate applies to every conditioning. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)
open ScalePrice.First.Arc (err err_nn)
open Signal (Separate)
open Image (Penalty Exposure)
open Connes.Dinur Connes.Dinur.Bridge
open Connes.Dinur.BridgeJoin (event event_nn event_le reject)
local notation "N₂" => BridgeJoin.sq
variable {ι κ I : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {price : I → Penalty} (S : Exposure (Feed.game r e c d (Feed.law d)) price ι κ)
open ScalePrice.Decoder (reverse reversed)
open ScalePrice.Wide (readAt)
variable (z : Context F) (a : Branch) (t : Bool) (ξ : ι × κ → ℂ)
local notation "δ₁" => displayL d z a
local notation "δ₂" => displayR d z a
local notation "T₀" => bill r e c d S
local notation "Sᵣ" => transposeExposure S
local notation "allData" => Draw.product (U (Pair F)) (U (Weight F))

lemma line_offset :
    linesMove d z S.u S.v ξ a t =
    (allData).E fun j =>
      (atL S δ₁ t ξ (Arc.key t j.1)+atL Sᵣ δ₂ t (reverse ξ) (Arc.key t j.1))/2 := by
  rw [linesMove,displacements,zoom]
  refine Draw.cong _ fun j => ?_
  rw [uniform_prod]
  have rev (u : ι × κ → ℂ) : N₂ (reverse u-reverse ξ) = N₂ (u-ξ) :=
    reversed (u-ξ)
  simp only [line_prompt,atBit,Bool.false_eq_true,if_false,if_true,stuff,ray,Draw.const,
    atL,displayL,displayR,transposeExposure,rev,div_eq_mul_inv,Draw.scale',Draw.add]

lemma book_offset :
    booksMove d z S.u S.v ξ a t =
    (allData).E fun j =>
      (atF S δ₁ t j.1 j.2 ξ+atF Sᵣ δ₂ (!t) j.1 j.2 (reverse ξ))/2 := by
  rw [booksMove,displacements,zoom]
  refine Draw.cong _ fun j => ?_
  have rev (u : ι × κ → ℂ) : N₂ (reverse u-reverse ξ) = N₂ (u-ξ) :=
    reversed (u-ξ)
  simp only [full_left,full_right,Draw.const,atF,displayL,displayR,transposeExposure,
    rev,div_eq_mul_inv,Draw.scale',Draw.add]

lemma pairing :
    moves d z S.u S.v ξ a t = (allData).E fun j => offsets S δ₁ δ₂ t j.1 j.2 ξ := by
  rw [moves,line_offset r e c d S,book_offset r e c d S]
  simp only [offsets,Draw.add,Draw.scale]

theorem by_windows
    (h : ∀ (M N : Window F (Prompt F)) (w : ι × κ → ℂ), Quote S M N r e c w) :
    BranchBound r e c d S := by
  intro pad w v
  have u := h (displayL d pad w) (displayR d pad w) v
  unfold Quote at u
  change _ ≤ 8610*coin.E (fun t => tariff r e c d T₀ pad w t) +
    1292*coin.E (fun t => moves d pad S.u S.v v w t)
  simp only [billed,pairing r e c d S]
  exact u

end MIPStar.GapFormal.HalfGap.Paired
end

/-! First product gap from a single improved decoder inequality. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Paired
open Signal (Draw)
open Finset
open scoped Classical
set_option maxHeartbeats 1350000
set_option synthInstance.maxSize 4096
open ScalePrice.First hiding line
open ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo High)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Wire (uniform_equiv uniform_prod)
open Feed (Control Ticket Colors Vault Prompt Flags Details)
open Form
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  (r : Root F) (e : Frame F) (c : Check) (d : Control F)

theorem paired_first (q : Fintype.card F = 2^18) (k : DecoderBound F) :
    (Feed.intermediate r e c d).qValue ≤ 1-0.38562 := by
  apply Feed.bound (price:=rates) r e c d q
  refine suffice _ _ _ _ ⟨0,rfl⟩ ?_
  intro L R _ _ _ _ T sep
  exact by_windows _ _ _ _ T fun M N w => quoted T M N w r e c q k sep

theorem good (w : Feed.Front F) (k : DecoderBound F) : w.Good :=
  paired_first _ _ _ _ w.G.q k

end MIPStar.GapFormal.HalfGap.Paired
end

/-! Raw decoder price for the paired first game. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
variable [Nonempty F] (S : Scan F ι)

/-- costrest.tex, with the raw-line margin in the reward (sec:cairn). -/
def Static (K : Op ι) : Prop :=
  ∀ (X : Op ι) (h : 0 ≤ X), X ≤ 1 →
    0.929*Ramp.reward h ≤ Ramp.digest S (Ramp.priceOp S ((0.939:ℝ) • K)) X

/-- Allow for the energy price change and retain 92.9 percent in the static estimate (sec:cairn). -/
theorem fixed {K : Op ι} (p : Covers S (Ramp.priceOp S K))
    (j : billSufficient S (Ramp.priceOp S K)) : Static S K := by
  intro X a b
  have e := billBase_bound S (Flow.initial_pos b) p j (initial_upper a)
  rw [cost_initial,energy_initial] at e
  have d := energy_nn S a.posSemidef.isHermitian.eq
  have c := positive_pair (covers_pos S p) (show 0 ≤ X^2 by
    rw [pow_two]
    exact square_pos a.posSemidef.isHermitian.eq)
  have h : 99/100*Ramp.reward a ≤ spectral billCash (Flow.initial X) := keep_reward a b
  have j : Ramp.priceOp S ((0.939:ℝ) • K) = (0.939:ℝ) • Ramp.priceOp S K := by
    rw [Ramp.price_eq,Ramp.price_eq,map_smul,smul_comm]
  rw [Ramp.digest,j,Matrix.smul_mul,tr_smul]
  norm_num [θ,billCE,β,ce,z,big,mult,lam] at e ⊢
  linarith only [e,d,c,h]
end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

noncomputable section

namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw.Price
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "C₁" => (Channel.variance (primary S))
local notation "P₁" => (Ramp.priceOp S (chargeOp m))
local notation "K₁" => ((1.24 : ℝ) • chargeOp m)
local notation "P₂" => (Ramp.priceOp S K₁)

/-- One block price covering both tests for the long reports (eq:deduct). -/
def Funded (S : Scan F ι) : Prop :=
  ∀ (X : Op ι), 0 ≤ X →
    lam*(1.24*pieces S X + (big-1.24)*whole S X) + big*(1-Bill.keep)*energy S X ≤
    1.24*(c₀*tr ((Channel.variance (primary S))*(X*X)) + lam/2*tr (leaked S*(X*X))) +
      (big-θ)*lam/2*(energy S X+drift S X)

/-- costrest.tex. The first-game score needs the smaller threshold 25*θ/31 (eq:deduct). -/
def ScoreBound : Prop :=
  ∀ (X : Op ι), 0 ≤ X → tr X = 1 →
    25*θ/31 ≤ 1-collision S X + 433/100*tr (C₁*X) + θ*κ₀*tr (resol S m.good * X)

/-- The price from the scaled charge is 1.24 times the original price (eq:deduct). -/
lemma scale_price : P₂ = (1.24:ℝ) • P₁ := by
  rw [Ramp.price_eq,Ramp.price_eq,map_smul,smul_comm]

/-- Scale the collision comparison to the raw test weights (eq:deduct). -/
lemma score_price (s : ScoreBound m) (X : Op ι) (h : 0 ≤ X) (q : tr X = 1) :
    θ ≤ 1.24*(1-collision S X) + tr (P₂*X) := by
  have e := bound_left (price_floor m) h
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,tr_add,tr_smul,tr_smul] at e
  have v : 433/100 ≤ c₀/f₀ := by norm_num [c₀,f₀,β,lam]
  have r := mul_le_mul_of_nonneg_right v (positive_pair (Player.primary_pos S) h)
  rw [scale_price m,Matrix.smul_mul,tr_smul]
  linarith only [s X h q,e,r]

/-- Pay for the separate and whole tests at the raw weights (eq:deduct). -/
lemma block_price (w : Funded S) (X : Op ι) (h : 0 ≤ X)
    (V : Action F ι) (v : Valid V) :
    lam*(1.24*pieces S X + (big-1.24)*whole S X) + big*(1-Bill.keep)*energy S X ≤
    tr (K₁*(X*X)) + (big-θ)*lam*effort S X V := by
  have f := mul_le_mul_of_nonneg_left (incoming S X V h v)
    (by norm_num [big,θ,lam] : 0 ≤ (big-θ)*lam)
  have g := mul_nonneg g_pos.le (positive_pair m.good_pos
    (square_pos h.posSemidef.isHermitian.eq))
  simp only [chargeOp,Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]
  linarith only [w X h,f,g]

end Raw.Price
end Grove
end MIPStar.GapFormal.ScalePrice
end

/-! Separate the leading atom before paying for random fibre collisions. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset Real SumTest
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {F A I B : Type} [Field F] [Fintype F] [Fintype A] [Fintype B] [Fintype I]
open Grove.Bill
variable [Nontrivial B] (p : Draw B)

/-- The leading weight leaves a nonnegative remainder. -/
lemma room : 0 ≤ 1-top p := by
  rw [sub_nonneg,top,← atom_self]
  refine (p.mono ?_).trans (p.const 1).le
  intro j
  split <;> norm_num

/-- Split off one maximizing atom, including a degenerate point law. -/
lemma remove :
    ∃ r : Draw B, ∀ i, (1-top p)*r.w i = if i = champion p.w then 0 else p.w i := by
  let a := fun i => if i = champion p.w then 0 else p.w i
  have pos (i) : 0 ≤ a i := by unfold a; split; exact le_rfl; exact p.pos _
  have total : ∑ i, a i = 1-top p := by
    have e (i) : a i = p.w i - if i = champion p.w then p.w i else 0 := by
      unfold a
      split <;> simp
    simp [e,sum_sub_distrib,p.total,top]
  rcases (room p).eq_or_lt with h|h
  · refine ⟨p,fun i => ?_⟩
    have k := single_le_sum (fun j _ => pos j) (mem_univ i)
    rw [total,← h] at k
    rw [← h,zero_mul]
    exact le_antisymm (pos i) k
  let r : Draw B := {
    w := fun i => a i/(1-top p)
    pos := fun i => div_nonneg (pos i) h.le
    total := by rw [← sum_div,total,div_self h.ne'] }
  exact ⟨r,fun i => mul_div_cancel₀ _ h.ne'⟩
variable (r : Draw B) (u : ∀ i, (1-top p)*r.w i = if i = champion p.w then 0 else p.w i)
include u

/-- Any single remaining atom is bounded by the runner up. -/
lemma second_le : (1-top p)*top r ≤ second p := by
  change (1-top p)*r.w (champion r.w) ≤ _
  rw [u]
  split
  · exact p.pos _
  · exact next_peak _ (by assumption)

/-- Away from the leading class, only accidental matches in the remainder cost anything. -/
lemma away (φ : B → A) (x : A) (k : φ (champion p.w) ≠ x) :
    (p.map φ).w x ≤ second p + (1-top p)*√(mass (r.map φ).w-mass r.w) := by
  have g : (p.map φ).w x = (1-top p)*(r.map φ).w x := by
    rw [← atom_mean,← atom_mean,Draw.E,Draw.E,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc,u]
    by_cases h : i = champion p.w
    · simp [h,k]
    · rw [if_neg h]
  have b := class_bound r φ x (show 0 ≤ top r from r.pos _) (fun j _ => peak r.w j)
  rw [g]
  refine (mul_le_mul_of_nonneg_left b (room p)).trans ?_
  rw [mul_add]
  exact add_le_add (second_le p r u) le_rfl

end MIPStar.GapFormal.ScalePrice.Wide.Fine
end

/-! Charge random errors to the non-leading atoms. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset Real
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {F A I B : Type} [Field F] [Fintype F] [Fintype A] [Fintype B] [Fintype I]
open Grove.Bill
variable [Nontrivial B] (q : Draw I) (φ : I → B → A) (f : I → A) (p : Draw B)

/-- Excess over the leading atom in the class where it lands. -/
def surplus (i : I) :=
  (p.map (φ i)).w (φ i (champion p.w))-top p

/-- Refined modal estimate with a charge proportional to the mass off the maximum. -/
theorem around {d : ℝ} (hd : 0 ≤ d) (h : HS.Collision q φ d) :
    home q φ f p ≤ top p*best q φ f + second p*(1-best q φ f) +
      (d+√d)*(1-top p) := by
  obtain ⟨r,u⟩ := remove p
  have k (i) : (p.map (φ i)).w (f i) ≤
      tier φ f p i + surplus φ p i + (1-top p)*√(extra φ r i) := by
    unfold tier
    by_cases g : φ i (champion p.w) = f i
    · rw [if_pos g,mul_one,add_sub_cancel,surplus,g,add_sub_cancel]
      exact le_add_of_nonneg_right (mul_nonneg (room p) (sqrt_nonneg _))
    rw [if_neg g,mul_zero,add_zero]
    exact (away p r u (φ i) _ g).trans
      (add_le_add (le_add_of_nonneg_right (sub_nonneg.mpr (atom_le p (φ i) _))) le_rfl)
  have a : q.E (tier φ f p) ≤ top p*best q φ f + second p*(1-best q φ f) := by
    have g := mul_le_mul_of_nonneg_left (agrees_le q φ f (champion p.w))
      (sub_nonneg.mpr (top_ge p))
    unfold tier
    rw [q.add,q.scale,q.const]
    unfold agrees at g
    linarith only [g]
  have b : q.E (surplus φ p) ≤ d*(1-top p) := by
    unfold surplus
    rw [q.sub,q.const,top]
    linarith only [random_fibre p q φ h (champion p.w)]
  have c : q.E (fun i => √(extra φ r i)) ≤ √d := by
    apply (avg_root q _ (fun i => excess_pos r (φ i))).trans
    rw [q.sub,q.const]
    refine sqrt_le_sqrt ((random_excess r q φ h).trans ?_)
    exact mul_le_of_le_one_right hd (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _))
  have e := q.mono k
  rw [q.add,q.add,q.scale] at e
  unfold home
  linarith only [e,a,b,mul_le_mul_of_nonneg_left c (room p)]

/-- Convert the improved class bound to a signed rank inequality. -/
theorem sharp {d : ℝ} (hd : 0 ≤ d) (h : HS.Collision q φ d) :
    signedHit q φ f p ≤ spread (Grove.Decode.row q φ p)*affinity q φ f +
      (d+2*(d+√d)*(1-top p)) := by
  have a := best_pos q φ f
  have b := sub_nonneg.mpr (best_cap q φ f)
  have k := mul_le_mul_of_nonneg_right (leader q φ p) a
  have g := mul_le_mul_of_nonneg_right (deputy q φ p h) b
  have s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (show 0 ≤ second p from p.pos _) (sub_le_self 1 a)) hd
  unfold signedHit rest spread affinity
  linarith only [around q φ f p hd h,k,g,s,mul_le_mul_of_nonneg_left (second_cap p) hd]

end MIPStar.GapFormal.ScalePrice.Wide.Fine
end

/-! Raw rank comparison at the paired decoder rate. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide.Fine
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Raw score threshold set to twenty five thirty-firsts of the terminal weight (sec:directions). -/
def fee : ℝ := 25*θ/31
variable {b a c G d t w s l x y z e r u v : ℝ}

/-- Derive the rank comparison at the lower raw threshold (sec:directions). -/
lemma rank_main (hw : 1-x+gamma*(x-y) ≤ fee) (hy : y ≤ u+c)
    (hu : u ≤ z-b*(b-w)/2) (hz : 2*z ≤ 1+b^2-(1+b)*l)
    (hx : 2*x ≥ 2*z+(r-b^2)+(t-l^2)) :
    1-2*fee ≤ main b l w r t+2*gamma*c := by
  unfold main diff gamma
  unfold gamma at hw
  linarith only [hw,hy,hu,hz,hx]

/-- The raw rank and covariance allowances contradict the threshold inequality (sec:directions). -/
lemma incompatible (p : 1-2*fee ≤ x+2*gamma*c) (q : 2*gamma*c ≤ 6/100)
    (k : x < 14/100) : False := by
  unfold fee θ at p
  linarith only [p,q,k]

/-- Pay for the covariance term at the raw collision rate (sec:directions). -/
lemma cov_price (hr : r-2*c ≤ v) (hw : w+gamma*v ≤ fee) (pw : 0 ≤ v)
    (hδ : (1-Grove.Raw.err)*e ≤ Grove.Raw.err*w)
    (bound : 2*c ≤ (radius+slack)*r + slack⁻¹*e) :
    2*gamma*c ≤ 6/100 := by
  rw [show slack⁻¹ = 100/7 by norm_num [slack]] at bound
  simp only [fee,θ,gamma,radius,slack,Grove.Raw.err] at hw hδ bound ⊢
  linarith only [hw,hδ,bound,hr,pw]
variable (ρ : Reports F)
variable (q : Fintype.card F = 2^18) (h : tariff ρ ≤ fee)
include q h

/-- Verify the final covariance budget for the raw report law (sec:directions). -/
theorem cov_paid :
    2*gamma*cov (U ρ) (P ρ) ≤ 6/100 := by
  refine cov_price ((cov_lower _ _).trans (dist_le ρ)) h (change_nn ρ) (d_bound ρ q) ?_
  exact (cov_upper _ _ q).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (internal_le ρ) (inv_nonneg.mpr slack_ok.le)))

end MIPStar.GapFormal.ScalePrice.Wide.Fine
end
