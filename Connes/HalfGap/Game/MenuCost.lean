import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Marginal
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Game.Transfer
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds

/-! Dinur/paper/costdirect.tex eq:directS and costrest.tex sec:sieve.
The remaining game argument can use just the concrete unnormalized
costs, a finite family of prices and the independent midpoint. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Menu
open ScalePrice (Style fair fair_E fair_swap UnitCost value)
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Finset
open Connes.Dinur.BridgeJoin
open Matrix
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {X D ι κ J : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Menu X} {V : X → X → D → D → Bool} {s : X → Style} {t : Sieve.Pattern}
  {price : J → Penalty} {hq : 0 ≤ (rate t)} (S : Exposure (m.game V (rate t) hq) price ι κ)

/-- Unnormalized direct estimate on the projected vectors (eq:directS). -/
def Estimate (m : Menu X) (V : X → X → D → D → Bool) (hq : 0 ≤ (rate t))
    (price : J → Penalty) (r : Rates) (p : Price) : Prop :=
  ∀ (U K : Type) [Fintype U] [Fintype K] [DecidableEq U] [DecidableEq K]
    (S : Exposure (m.game V (rate t) hq) price U K), Separate S →
    r.gap*(N₂ (center S)+spread S) ≤
      p.h*m.activeLoss ((rate t) * fee t) (Signal.loss S) +
        p.t*m.integrate (rate t) (fun z => S.D z.1 z.2)
variable {r : Rates} {p : Price}

/-- Convert the vector estimate into the signed one-coordinate cost inequality (eq:directS). -/
theorem Estimate.unit [Nonempty D] [Fintype J] (e : m.Estimate V hq price r p)
    (v : m.Valid) (h : m.Typed s) (hp : Strong (rate t)) :
    UnitCost (m.game V (rate t) hq)
      (due (m.physical V) m.active (classify s) t r p (m.tilt s (rate t))) p.t := by
  intro U K _ _ _ _ ψ M N f g hf hg hM hN
  let H := m.game V (rate t) hq
  obtain ⟨L⟩ := refinement price M f (leftLaw H) (left_nn H)
    (fun _ => posterior_total _) hf hM
  obtain ⟨R⟩ := refinement price N g (rightLaw H) (right_nn H)
    (fun _ => posterior_total _) hg hN
  let S := expose L R ψ
  have hL (x y) : Signal.loss S x y =
      ∑ u, ∑ w, if V x y u w then 0 else BridgeJoin.pair ψ (f x u) (g y w) := by
    have inv (b : Bool) (x : ℝ) : (if !b then x else 0) = (if b then 0 else x) := by
      cases b <;> rfl
    change event ((expose L R ψ).z x y) (L.P x).toProjectors (R.P y).toProjectors
      (reject H x y) = _
    simp only [event,reject,expose_law,inv]
    try rfl
  have hz (x y) : ∑ u, ∑ w, BridgeJoin.pair ψ (f x u) (g y w) = N₂ (S.z x y) := by
    simp only [← BridgeJoin.pair_sum_r,← BridgeJoin.pair_sum_l,hM,hN]
    change _ = N₂ ((L.V x ⊗ₖ R.V y) *ᵥ ψ)
    rw [sq_factor,L.exact_gram,R.exact_gram]
  have hD : m.integrate (rate t) (fun z => S.D z.1 z.2) =
      W.U (rate t)*(leftCost H ψ M N + rightCost H ψ M N) := by
    rw [avg_eq (V:=V) (hq:=hq) S.D]
    exact congrArg _ (expose_cost L R ψ)
  have he := e _ _ S (separate L R ψ)
  rw [hD] at he
  apply le_of_mul_le_mul_left _ (W.U_pos hq)
  unfold value
  rw [m.price_eq V s r p t h v hq hp (fun x y u w => BridgeJoin.pair ψ (f x u) (g y w))]
  simp only [hz,← hL]
  rw [independent_mass S h v hp,sub_le_iff_le_add]
  exact he.trans_eq (by unfold H; ring)
open HalfGapRun

def inspect [Nonempty D] [Fintype J] (v : m.Valid) (h : m.Typed s) (c : Sieve.Row)
    (hf : c.base.Fit) (hs : Strong (rate c.base)) (hv : W.second (rate c.base) - 1 ≤ r.var)
    (e : m.Estimate V hs.nn price r p) :
    Inspection (m.physical V) m.active (classify s) c r p where
  H := m.game V (rate c.base) hs.nn
  U := W.U (rate c.base)
  w := m.tilt s (rate c.base)
  fit := hf
  skip := m.skipLaw h v V c.base hf hs.nn
  positive x y := mul_nonneg
    (ScalePrice.Coin.skip_pos (hs _) (m.active.bounds x y)).le (W.mid_nn hs ..)
  normalized := h.mean v hs V
  variance := (h.centered v _ V hs).trans hv
  cost := e.unit v h hs

lemma strong0 : Strong (rate c0.base) :=
  fun i => (rate_range _ ok0.1 (by unfold Positive; decide) i).1

lemma strong1 : Strong (rate c1.base) :=
  fun i => (rate_range _ ok1.1 (by unfold Positive; decide) i).1

theorem from_both [Nonempty D] [Fintype J] (v : m.Valid) (h : m.Typed s)
    (hc : Comparison (m.physical V))
    (a : m.Estimate V strong0.nn price r0 a0)
    (b : m.Estimate V strong1.nn price r1 a1) :
    ((m.physical V).pow 2843).qValue ≤ 4965836489/9944987188 :=
  uncapped_bound (by rw [physical,total,W.total]; norm_num) hc
    (inspect v h c0 ok0.1 strong0 W.var0 a)
    (inspect v h c1 ok1.1 strong1 W.var1 b)

end MIPStar.GapFormal.HalfGap.Menu
end

/-! Dinur/paper/costlinden.tex, costreuse.tex and costlindenprice.tex.
Alphabets of a single trial. No role for the trial mixture, slot number
or unrevealed parameters is included in a prompt. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Signal Connes.Dinur Finset
open ScalePrice (Style)
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Index in the list of linear weights on the discrepancy array. -/
abbrev Weight := Fin (2^66)

/-- The full player sees one common list index for all 16 hashes. -/
abbrev Index := Fin (2^24)

/-- Alphabet of a nine-bit tag. -/
abbrev Nine := Fin 512

/-- Alphabet of a seven-bit digest entry. -/
abbrev Seven := Fin 128

/-- The 29-bit list index and the shared nine-bit key component. -/
abbrev BatchKey := Fin (2^29) × Nine

/-- A point in the directional coordinates of the degree test. -/
abbrev Point (F : Type) := Fin 17 → F

abbrev Line (F : Type) := Point F

abbrev Batch (F : Type) := Point F × Point F × BatchKey

/-- The full prompt does not reveal the selector coordinate. -/
abbrev Path (F : Type) := Fin 16 → F

abbrev Packet (F : Type) := Path F × Index

abbrev Pair (X : Type) := X × X × Weight

/-- Coordinates of a continuation preceding the selected stage. -/
abbrev Past (F : Type) (j : Fin 16) := Fin j.val → F

/-- A stage number and its dependent prefix. -/
abbrev Short (F : Type) := Σ j : Fin 16, Past F j

/-- Format-tagged disjoint union. The line contains a direction index and 16 intercepts. The
batch has two unrestricted vectors and a key. -/
abbrev Prompt (X F : Type) :=
  (X × Line F) ⊕ (X × Batch F) ⊕
  (Pair X × Packet F) ⊕ (Pair X × Short F)

/-- Fourteen coefficients of a degree-at-most-thirteen line answer. -/
abbrev Word (F : Type) := Fin 14 → F

/-- Twelve compressed entries of seven bits each. -/
abbrev Digest := Fin 12 → Seven

/-- The start, 15 shortened boundaries, five selector entries and 16 hashes. -/
abbrev Chain (F : Type) := F × (Fin 15 → Fin 32768) × (Fin 5 → F) × (Fin 16 → Fin 256)

/-- Forty coefficients of a degree-at-most-thirty-nine report. -/
abbrev Report (F : Type) := Fin 40 → F

/-- Only one component is read and encoded per prompt. -/
abbrev Reply (F : Type) := Word F × Digest × Chain F × Report F
variable {X F : Type} [Fintype X] [Fintype F]

/-- Form a line prompt at the stated address. -/
def line (i : X) (w : Line F) : Prompt X F := .inl (i,w)

/-- Form a keyed batch prompt at the stated address. -/
def batch (i : X) (b : Batch F) : Prompt X F := .inr (.inl (i,b))

/-- Send the full continuation at a chosen ordered pair. -/
def full (t : Pair X) (r : Packet F) : Prompt X F := .inr (.inr (.inl (t,r)))

/-- Send only the stage and past continuation at a chosen pair. -/
def short (t : Pair X) (j : Fin 16) (u : Past F j) : Prompt X F :=
  .inr (.inr (.inr (t,⟨j,u⟩)))

/-- The first vertex is local. -/
def front (t : Pair X) : X := t.1

def back (t : Pair X) : Pair X := (t.2.1,t.1,t.2.2)

/-- Extract the local address at which a prompt is answered. -/
def site : Prompt X F → X
  | .inl z => z.1
  | .inr (.inl z) => z.1
  | .inr (.inr (.inl z)) => front z.1
  | .inr (.inr (.inr z)) => front z.1

inductive Form where
  | line
  | batch
  | full
  | part (j : Fin 16)
  deriving Fintype, DecidableEq

def style : Form → Style
  | .line => .line
  | .batch => .batch
  | .full => .full
  | .part _ => .short

def kind : Prompt X F → Form
  | .inl _ => .line
  | .inr (.inl _) => .batch
  | .inr (.inr (.inl _)) => .full
  | .inr (.inr (.inr z)) => .part z.2.1

def widths : WidthLaw Form where
  p
    | .line => Binary.line
    | .batch => Binary.batch
    | .full => Binary.full
    | .part _ => Binary.part / 16
  ask
    | .line => 1674
    | .batch => 3062
    | .full => 2420
    | .part j => 1191+72*j.val
  reply
    | .line => 252
    | .batch => 84
    | .full => 461
    | .part _ => 720

/-- Restrict a continuation point to the coordinates preceding a stage. -/
def past (j : Fin 16) (u : Path F) : Past F j := fun i => u ⟨i.val,lt_trans i.isLt j.isLt⟩

/-- Splice a fixed past with a fresh challenge suffix and hash index. -/
def join (j : Fin 16) (u : Path F) (z : Packet F) : Packet F :=
  (fun i => if i < j then u i else z.1 i,z.2)

omit [Fintype F] in
/-- Splicing leaves the visible past unchanged. -/
theorem past_join (j : Fin 16) (u : Path F) (z : Packet F) :
    past j (join j u z).1 = past j u := by
  funext i
  exact if_pos i.isLt

omit [Fintype F] in
/-- Splicing takes the current challenge from the fresh suffix. -/
lemma now (j : Fin 16) (u : Path F) (z : Packet F) : (join j u z).1 j = z.1 j :=
  if_neg (lt_irrefl _)

end MIPStar.GapFormal.HalfGap.Wire
end

/-! Dinur/paper/costlinden.tex and costreuse.tex with the widths used
in costlindenprice.tex. Kraft count for the actual tagged union. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Signal Connes.Dinur Finset
open ScalePrice (Style)
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical
variable {X F : Type} [Fintype X] [Fintype F]

/-- Only the vertex width and field size enter the packet count. -/
structure Sizes (X F : Type) [Fintype X] [Fintype F] : Prop where
  x : Fintype.card X = 2^112
  field : Fintype.card F = 2^18

namespace Sizes
set_option exponentiation.threshold 2048
variable (h : Sizes X F)
include h

lemma pair : Fintype.card (Pair X) = 2^290 := by
  rw [Fintype.card_prod,Fintype.card_prod,h.x,Fintype.card_fin]
  decide

lemma shapes :
    Fintype.card (X × Line F) = 2^418 ∧ Fintype.card (X × Batch F) = 2^762 ∧
    Fintype.card (Pair X × Packet F) = 2^602 := by
  simp only [Pair,Weight,Line,Point,Batch,BatchKey,Nine,Packet,Path,Index,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,h.field,h.x]
  decide

lemma prefix_sz (j : Fin 16) :
    Fintype.card (Pair X)*Fintype.card (Past F j) = 2^(290+18*j.val) := by
  simp only [h.pair,Past,Fintype.card_fun,Fintype.card_fin,h.field,← pow_mul,pow_add]

omit h in
lemma volume {n b : ℕ} (a : ℕ) (e : n = 2^b) : (n:ℝ)*z^(4*b+a) = z^a := by
  rw [e,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_mul,z4,inv_pow,
    ← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]

def size (x : Prompt X F) := z ^ widths.ask (kind x)

lemma kraft_short :
    (∑ x : Pair X × Short F, size (.inr (.inr (.inr x)))) = 16*z^31 := by
  rw [Fintype.sum_prod_type]
  change (∑ _ : Pair X, ∑ s : Short F, z^(1191+72*s.1.val)) = _
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.sum_sigma,Finset.mul_sum]
  refine Eq.trans (sum_congr rfl (g:=fun _ => z^31) ?_) (by simp)
  intro j _
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,
    show 1191+72*j.val = 4*(290+18*j.val)+31 by omega]
  exact volume 31 (h.prefix_sz j)

theorem capacity :
    (∑ x : Prompt X F, z ^ widths.ask (kind x)) ≤ 1 := by
  change (∑ x : Prompt X F, size x) ≤ 1
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,h.kraft_short]
  change (∑ _ : X × Line F, z^(4*418+2)) +
    ((∑ _ : X × Batch F, z^(4*762+14)) +
      ((∑ _ : Pair X × Packet F, z^(4*602+12)) + 16*z^31)) ≤ 1
  simp only [sum_const,card_univ,nsmul_eq_mul,volume 2 h.shapes.1,
    volume 14 h.shapes.2.1,volume 12 h.shapes.2.2,← add_assoc]
  exact headers.le

theorem kraft : (∑ x : Prompt X F, ((2:ℝ)⁻¹)^widths.ask (kind x)) ≤ 1 := by
  have e : (2:ℝ)⁻¹ ≤ z := by
    rw [← z4]
    simpa using pow_le_pow_of_le_one zpos zone (show 1 ≤ 4 by decide)
  exact (sum_le_sum fun x _ => pow_le_pow_left₀ (by norm_num) e _).trans h.capacity

end Sizes
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Dinur/paper/costlindenprice.tex, costlinden.tex. Reply fields
selected by the prompt. Values of untransmitted fields are irrelevant. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Signal Connes.Dinur Finset
open ScalePrice (Style)
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical
variable {X F : Type} [Fintype X] [Fintype F]

/-- Equality on the one answer field read by this prompt. -/
def Same : Prompt X F → Reply F → Reply F → Prop
  | .inl _, b, e => b.1 = e.1
  | .inr (.inl _), b, e => b.2.1 = e.2.1
  | .inr (.inr (.inl _)), b, e => b.2.2.1 = e.2.2.1
  | .inr (.inr (.inr _)), b, e => b.2.2.2 = e.2.2.2
open ScalePrice.Wire (store)

namespace Sizes
set_option exponentiation.threshold 2048
variable (h : Sizes X F) [Nonempty F]
include h

omit [Nonempty F] in
/-- Each of the four reply components fits its prescribed bit width. -/
lemma answer_sizes :
    Fintype.card (Word F) ≤ 2^252 ∧ Fintype.card Digest ≤ 2^84 ∧
    Fintype.card (Chain F) ≤ 2^461 ∧ Fintype.card (Report F) ≤ 2^720 := by
  simp only [Word,Digest,Chain,Report,Seven,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_prod,h.field]
  decide

/-- Encode the relevant field and recover it exactly on decoding. -/
lemma answer (x : Prompt X F) :
    ∃ (put : Reply F → Fin (2^widths.reply (kind x)))
      (get : Fin (2^widths.reply (kind x)) → Reply F), ∀ b, Same x (get (put b)) b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.answer_sizes
  rcases x with (⟨x,w⟩|⟨x,w⟩|⟨t,r⟩|⟨t,j,u⟩)
  · exact store (fun b : Reply F => b.1) h₁
  · exact store (fun b : Reply F => b.2.1) h₂
  · exact store (fun b : Reply F => b.2.2.1) h₃
  · exact store (n:=widths.reply (.part j)) (fun b : Reply F => b.2.2.2)
      h₄

/-- Construct a codec with the physical formats and the required answer round trip. -/
theorem codec :
    ∃ c : Codec widths (Prompt X F) (Reply F), c.kind = kind ∧
      ∀ x b, Same x (c.get x (c.put x b)) b := by
  choose put get hsame using h.answer
  exact ⟨⟨kind,h.kraft,put,get⟩,rfl,hsame⟩

end Sizes
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Each style fixes its format except for the uniform stage number. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Menu
open Finset Wire Binary
open ScalePrice (Style)
open scoped Classical
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X] {m : Menu X} {f : X → Form}

def formats (g : Form → ℝ) : Style → ℝ
  | .line => g .line
  | .batch => g .batch
  | .full => g .full
  | .short => (∑ j, g (.part j))/16

def Profile (m : Menu X) (f : X → Form) : Prop :=
  ∀ i g, (m.side i).E (fun x => g (f x)) = formats g i

theorem Profile.typed (h : m.Profile f) : m.Typed (fun x => style (f x)) := by
  intro s x hx
  by_contra ne
  have e := h s (fun j => if style j = style (f x) then 1 else 0)
  have hpos : 0 < (m.side s).E (fun y => if style (f y) = style (f x) then 1 else 0) := by
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f:=fun y => (m.side s).w y * (if style (f y) = style (f x) then 1 else 0))
      ?_ (mem_univ x))
    · simpa using lt_of_le_of_ne ((m.side s).pos x) (Ne.symm hx)
    · intro y _
      dsimp only
      split <;> simp [(m.side s).pos y]
  rw [e] at hpos
  change ¬ style (f x) = s at ne
  generalize style (f x) = s₀ at hpos ne
  cases s <;> simp [formats,style,Ne.symm ne] at hpos

def physicalMean (g : Form → ℝ) :=
  Binary.line*g .line + Binary.batch*g .batch + Binary.full*g .full +
    Binary.part*formats g .short

lemma massStyle :
    W.h 1 .line = Binary.line ∧ W.h 1 .batch = Binary.batch ∧
    W.h 1 .full = Binary.full ∧ W.h 1 .short = Binary.part := by
  norm_num [W.h,W.P,W.J,W.A,W.I,W.C,W.B,W.L,W.R,W.u,W.F,W.both,
    Binary.line,Binary.batch,Binary.full,Binary.part]

theorem Profile.both (h : m.Profile f) (v : m.Valid) (V : X → X → D → D → Bool)
    (g : Form → ℝ) :
    GapFormal.avg (m.physical V) (fun x _ => g (f x)) = physicalMean g ∧
    GapFormal.avg (m.physical V) (fun _ y => g (f y)) = physicalMean g := by
  obtain ⟨l,b,a,c⟩ := massStyle
  constructor
  · rw [physical,m.avg_game,W.total,div_one,m.left v 1 (fun x => g (f x))]
    simp only [h _ g,l,b,a,c]
    rfl
  · rw [physical,m.avg_game,W.total,div_one,m.right v 1 (fun x => g (f x))]
    simp only [h _ g,l,b,a,c]
    rfl

theorem Profile.marginals (h : m.Profile f) (v : m.Valid) (V : X → X → D → D → Bool) :
    Marginals (m.physical V) (fun x => widths.ask (f x)) (fun x => widths.reply (f x)) := by
  have q (g : ℕ → ℝ) : physicalMean (fun i => g (widths.ask i)) = Q g := by
    simp only [physicalMean,widths,formats,Q,
      Fin.sum_univ_eq_sum_range (fun j => g (1191+72*j))]
    ring
  have a (g : ℕ → ℝ) : physicalMean (fun i => g (widths.reply i)) = Binary.A g := by
    simp [physicalMean,widths,formats,Binary.A]
    ring
  exact ⟨fun g => (h.both v V _).1.trans (q g),fun g => (h.both v V _).2.trans (q g),
    fun g => (h.both v V _).1.trans (a g),fun g => (h.both v V _).2.trans (a g)⟩

end MIPStar.GapFormal.HalfGap.Menu
end

/-! Reduction to two unnormalized estimates for the explicit message types. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Signal Connes.Dinur HalfGapRun Menu
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {X F J : Type} [Fintype X] [Fintype F] [Nonempty X] [Nonempty F]
  [Fintype J] {price : J → Image.Penalty} {m : Menu (Prompt X F)}
  {V : Prompt X F → Prompt X F → Reply F → Reply F → Bool}

def Stable (V : Prompt X F → Prompt X F → Reply F → Reply F → Bool) :=
  ∀ x y u v w t, Same x w u → Same y t v → V x y u v = true → V x y w t = true

theorem trial (h : Sizes X F) (v : m.Valid) (o : m.Rational) (f : m.Profile kind)
    (cmp : Comparison (m.physical V)) (mirror : Mirrors V) (st : Stable V)
    (a : m.Estimate V strong0.nn price r0 a0) (b : m.Estimate V strong1.nn price r1 a1) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  obtain ⟨c,hc,k⟩ := h.codec
  have u : Slot (m.physical V) c := by
    refine ⟨by rw [physical,HalfGap.Menu.total,W.total]; norm_num,o.discrete V,mirror,?_,?_,?_⟩
    · exact fun x y i j => st x y i j _ _ (k x i) (k y j)
    · unfold cost bits
      rw [hc]
      exact f.marginals v V
    · unfold cost
      rw [hc]
      exact h.capacity
  exact pack _ c u (from_both v f.typed cmp a b)

end MIPStar.GapFormal.HalfGap.Wire
end
