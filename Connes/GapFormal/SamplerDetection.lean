import Connes.GapFormal.AnchorGap
import Connes.GapFormal.ThreeOrigins

/-! Dinur/paper/costprices.tex, tests P,J,I,A,C,B. All oriented
pairs come from one address law and the same conditional line draws (sec:prices). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1400000

section
variable {A T L F X D R : Type} [Fintype T]
  [Fintype X] [Fintype D] [Fintype R] {d : Anchors A T L F}

/-- R contains the fresh challenge vector and the independent hash. The prefix map forgets this
hash and all current and later challenges. The other address and all shared weights are included
in T. -/
structure Sampler (d : Anchors A T L F) (X R : Type) [Fintype X] [Fintype R] where
  atAddr : A → LocalTests X
  data : Draw R
  full : T → R → X
  through : T → R → Draw X
  short : T → R → Fin 18 → X

namespace Sampler
variable (a : Sampler d X R)

/-- Local tests at the selected address. -/
def loc (z : T) := a.atAddr (d.addr z)

/-- Joint draw of the comparison prompt and one continuation. -/
def tape := d.sample.product a.data
/-- Uniform choice among the eighteen prefix stages. -/
def stages := Draw.uniform (Fin 18)
/-- Induced law of one complete transcript prompt. -/
def fullSide := a.tape.map fun z => a.full z.1 z.2
/-- Induced law of one short prompt at a random stage. -/
def shortSide := (a.tape.product stages).map fun z => a.short z.1.1 z.1.2 z.2
/-- Pair a sampled line with the corresponding complete transcript. -/
def inspectLine : Draw (X × X) :=
  a.tape.bind fun z => (a.through z.1 z.2).map fun x => (x,a.full z.1 z.2)
/-- Pair a full prompt with its prefix at the selected stage. -/
def inspectStage : Draw (X × X) :=
  (a.tape.product stages).map fun z => (a.full z.1.1 z.1.2,a.short z.1.1 z.1.2 z.2)

/-- In the cross comparison, the first decoder on the left predicts the first address. That
address's full prompt must go to the right. -/
def two := d.sample.product (a.data.product a.data)
/-- Build the full prompts of a cross test from two continuations. -/
def crossPair (z : T × R × R) := (a.full (d.back z.1) z.2.2,a.full z.1 z.2.1)
/-- Joint draw for the cross comparison. -/
def cross := a.two.map a.crossPair

/-- Assemble the six role laws and their four prompt marginals. -/
def menu : Menu X where
  side
    | .line => d.sample.bind fun z => (a.loc z).line
    | .batch => d.sample.bind fun z => (a.loc z).batch
    | .full => a.fullSide
    | .short => a.shortSide
  P := d.sample.bind fun z => (a.loc z).P
  J := d.sample.bind fun z => (a.loc z).J
  I := d.sample.bind fun z => (a.loc z).I
  A := a.inspectLine
  C := a.inspectStage
  B := a.cross

/-- Local test validity and consistency of the line marginal across continuations. -/
structure Valid : Prop where
  localLaw : ∀ i, (a.atAddr i).Valid
  swap : ∀ i f, (a.atAddr i).P.E (fun z => f z.swap) = (a.atAddr i).P.E f
  throughLaw : ∀ t f, a.data.E (fun r => (a.through t r).E f) = (a.loc t).line.E f

/-- Rationality conditions on the finite draws used in the sampler. -/
structure Rational : Prop where
  sample : FiniteOdds d.sample
  data : FiniteOdds a.data
  line : ∀ i, FiniteOdds (a.atAddr i).line
  batch : ∀ i, FiniteOdds (a.atAddr i).batch
  p : ∀ i, FiniteOdds (a.atAddr i).P
  j : ∀ i, FiniteOdds (a.atAddr i).J
  through : ∀ z r, FiniteOdds (a.through z r)

/-- Pass rationality of the component draws to the physical menu. -/
theorem Rational.odds {a : Sampler d X R} (h : a.Rational) : a.menu.Rational := by
  have ht := h.sample.product h.data
  have hs := ht.product (FiniteOdds.uniform (Fin 18))
  constructor
  · intro i
    cases i
    · exact h.sample.bind fun _ => h.line _
    · exact h.sample.bind fun _ => h.batch _
    · exact ht.map _
    · exact hs.map _
  · exact h.sample.bind fun _ => h.p _
  · exact h.sample.bind fun _ => h.j _
  · exact h.sample.bind fun _ => (h.batch _).product (h.batch _)
  · exact ht.bind fun z => (h.through z.1 z.2).map _
  · exact hs.map _
  · exact (h.sample.product (h.data.product h.data)).map _

end Sampler

end

/-! Dinur/paper/costprices.tex test B, costreuse.tex. Two independent
full continuations, with roles reversed at the two addresses (sec:prices). -/
variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler

variable (a : Sampler d X R)

/-- Two continuations leave the selected anchor law unchanged. -/
lemma two_addr (f : T → ℝ) :
    a.two.E (fun z => f z.1) = d.sample.E f := by
  simp only [two,Draw.product_E,Draw.const]

/-- The reversed anchor also retains the original law. -/
lemma two_back (f : T → ℝ) :
    a.two.E (fun z => f (d.back z.1)) = d.sample.E f :=
  (a.two_addr (fun z => f (d.back z))).trans (d.symm f)

/-- The first continuation has the single-tape law. -/
lemma two_first (f : T → R → ℝ) :
    a.two.E (fun z => f z.1 z.2.1) = a.tape.E (fun z => f z.1 z.2) := by
  simp only [two,tape,Draw.product_E,Draw.const]

/-- The second continuation has the single-tape law at the reversed anchor. -/
lemma two_second (f : T → R → ℝ) :
    a.two.E (fun z => f (d.back z.1) z.2.2) = a.tape.E (fun z => f z.1 z.2) := by
  simp only [two,tape,Draw.product_E,Draw.const]
  exact d.symm (fun z => a.data.E (f z))

/-- Exchanging the two full prompts preserves the cross law. -/
lemma cross_swap (f : X × X → ℝ) :
    a.cross.E (fun z => f z.swap) = a.cross.E f := by
  simp only [cross,crossPair,two,Draw.product_E,Draw.map_E]
  conv_rhs =>
    rw [← d.symm]
    simp only [d.twice]
  refine d.sample.cong fun z => ?_
  exact a.data.flip a.data (fun x y => f (a.full z x,a.full (d.back z) y))

/-- Fair orientation of the cross test agrees with its two-continuation construction. -/
theorem same_cross (f : X × X → ℝ) :
    (fair a.menu.B).E f = a.two.E (fun z => f (a.crossPair z)) := by
  change (fair a.cross).E f = _
  rw [fair_E,a.cross_swap,add_self_div_two,cross,Draw.map_E]

/-- The first cross prompt has the ordinary full marginal. -/
lemma full_left (f : X → ℝ) :
    a.two.E (fun z => f (a.crossPair z).1) = a.fullSide.E f := by
  rw [fullSide,Draw.map_E]
  exact a.two_second fun t r => f (a.full t r)

/-- The second cross prompt has the same full marginal. -/
lemma full_right (f : X → ℝ) :
    a.two.E (fun z => f (a.crossPair z).2) = a.fullSide.E f := by
  rw [fullSide,Draw.map_E]
  exact a.two_first fun t r => f (a.full t r)

/-- Both decoder addresses have the unconditional local mixture. Both physical full roles have
the unconditioned full-prompt law. -/
theorem margins : Origins.Margins a.two a.menu (fun z => a.loc z.1)
    (fun z => a.loc (d.back z.1)) a.crossPair := by
  refine ⟨?_,?_,a.full_left,a.full_right⟩
  · intro f
    rw [a.two_addr (fun z => (a.loc z).line.E f),a.two_back (fun z => (a.loc z).line.E f),
      add_self_div_two]
    exact (d.sample.bind_E (fun z => (a.loc z).line) f).symm
  · intro f
    rw [a.two_addr (fun z => (a.loc z).batch.E f),a.two_back (fun z => (a.loc z).batch.E f),
      add_self_div_two]
    exact (d.sample.bind_E (fun z => (a.loc z).batch) f).symm

/-! Dinur/paper/costprices.tex. Recover the joint test marginals before
conditioning on any measurements (sec:prices). -/
section

/-- Two independent draws from the same law are exchangeable. -/
lemma self_swap (p : Draw X) (f : X × X → ℝ) :
    (p.product p).E (fun z => f z.swap)=(p.product p).E f := by
  rw [Draw.product_E,Draw.product_E]
  exact p.flip p (fun i j => f (j,i))

/-- Recover the physical pilot by averaging local batch pairs. -/
lemma pilot (f : X × X → ℝ) :
    (fair a.menu.I).E f = d.sample.E fun i => (a.loc i).I.E f := by
  simp only [menu,fair_E,Draw.bind_E,LocalTests.I,self_swap,add_self_div_two]

/-- Recover the measured line and batch law from its two oriented local draws. -/
lemma batch (f : X × X → ℝ) :
    (fair a.menu.J).E f = d.sample.E fun i => (fair (a.loc i).J).E f := by
  simp only [menu,fair_E,Draw.bind_E,div_eq_mul_inv,d.sample.scale',d.sample.add]

variable {a} (h : a.Valid)
include h

/-- The local two-line test averages to the physical P law. -/
lemma Valid.line (f : X × X → ℝ) :
    (fair a.menu.P).E f = d.sample.E fun i => (a.loc i).P.E f := by
  simp only [menu,fair_E,Draw.bind_E,loc,h.swap,add_self_div_two]

/-- Validity of the sampler implies validity at each selected anchor. -/
lemma Valid.loc (z : T) : (a.loc z).Valid := h.localLaw _

/-- Verify all six physical role marginals. -/
theorem Valid.menu_valid : a.menu.Valid := by
  constructor
  · constructor <;> intro f
    · simp only [menu,Draw.bind_E,(h.loc _).lines.left]
    · simp only [menu,Draw.bind_E,(h.loc _).lines.right]
  · constructor <;> intro f
    · simp only [menu,Draw.bind_E,(h.loc _).batches.left]
    · simp only [menu,Draw.bind_E,(h.loc _).batches.right]
  · constructor <;> intro f <;>
      simp only [menu,LocalTests.I,Draw.bind_E,Draw.product_E,Draw.const]
  · constructor <;> intro f <;>
      simp only [menu,inspectLine,tape,Draw.bind_E,Draw.map_E,Draw.product_E,
        h.throughLaw,fullSide,Draw.const]
  · constructor <;> intro f <;>
      simp only [menu,inspectStage,shortSide,fullSide,Draw.map_E,Draw.product_E,Draw.const]
  · intro f
    rw [a.same_cross]
    exact a.full_left _

end

/-! Dinur/paper/costdirect.tex eq:directS, integrating local bills at
their exact conditional and physical laws. -/
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)

/-- No compatibility rule rejects two batch prompts. -/
def Passive (a : Sampler d X R) (V : X → X → D → D → Bool) : Prop :=
  ∀ i x y, (a.atAddr i).batch.w x ≠ 0 → (a.atAddr i).batch.w y ≠ 0 →
    ∀ b c, V x y b c = true

/-- The passive batch pilot incurs no rejection loss. -/
lemma pilot_loss (h : a.Passive V) (i : A) :
    E₂ (a.atAddr i).I (Signal.loss S) = 0 := by
  rw [E₂,LocalTests.I,Draw.product_E]
  let p := (a.atAddr i).batch
  change p.E (fun x => p.E fun y => Signal.loss S x y) = _
  rw [Draw.E]
  refine sum_eq_zero fun x _ => ?_
  by_cases he : p.w x = 0
  · rw [he,zero_mul]
  rw [Draw.E]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => ?_)
  by_cases hf : p.w y = 0
  · rw [hf,zero_mul]
  change p.w y*event _ _ _ (fun b c => !(V x y b c)) = 0
  simp only [event,h _ _ _ he hf,Bool.not_true,Bool.false_eq_true,if_false,
    sum_const_zero,mul_zero]

/-- The average local price is exactly the measured mixed price. -/
lemma integrated (ha : a.Valid) :
    d.sample.E (fun z => (a.loc z).totalBill S) = (Menu.ledger S t).mixed := by
  simp only [Ledger.mixed,Ledger.rest,Menu.ledger,Menu.tested,
    LocalTests.totalBill,LocalTests.billed,E₂,ha.line,a.batch,a.pilot,
    d.sample.add,d.sample.scale]
  ring

/-- Integrate the line-only price under the physical two-line law. -/
lemma pure_fee (ha : a.Valid) :
    d.sample.E (fun z => (a.loc z).lineBill S) =
    (1+1/(f.tp-1))*E₂ (fair a.menu.P) (Signal.loss S)+f.TP*E₂ (fair a.menu.P) S.D := by
  simp only [LocalTests.lineBill,E₂,ha.line,d.sample.add,d.sample.scale]

/-- The two-continuation cost equals the cross entry of the ledger. -/
lemma cross_fee :
    a.two.E (fun z => HS.stageBill f S (a.crossPair z).1 (a.crossPair z).2) =
      (Menu.ledger S t).B := by
  simp only [HS.stageBill,Menu.ledger,Menu.tested,E₂,a.same_cross,a.two.add,a.two.scale]

/-- A uniform stage comparison costs the prefix entry of the ledger. -/
lemma stage_fee :
    (fair a.menu.C).E (fun z => HS.stageBill f S z.1 z.2) = (Menu.ledger S t).C := by
  simp only [HS.stageBill,Menu.ledger,Menu.tested,E₂,Draw.add,Draw.scale]

/-! Dinur/paper/costmoving.tex eq:mixroot and costdirect.tex. One
displaced center per address for both orientations and all local tests. -/
open Real

/-- Data used by the decoder failure and the two costs of movement. -/
structure Centers (C : A → ι × κ → ℂ) : Prop where
  joint : ∀ i, (a.atAddr i).jointCost S (C i) ≤ t.T*(a.atAddr i).totalBill S
  move : ∀ i, N₂ ((a.atAddr i).mid S-C i) ≤ t.c*(a.atAddr i).varAt S
  line : ∀ i, N₂ ((a.atAddr i).lineMid S-C i) ≤
    W.centerDrift t^2*(t.T*(a.atAddr i).totalBill S)

/-- Choose one feasible displaced center per address. -/
theorem centers (ha : a.Valid) (hi : a.Passive V) : ∃ C, a.Centers S C := by
  choose C he hm hl using fun i => (ha.localLaw i).centers S (a.pilot_loss S hi i)
  exact ⟨C,he,hm,hl⟩

/-- Pure line midpoint at an anchor. -/
def pure (z : T) := (a.loc z).lineMid S

/-- Bound average midpoint variation by the physical line charge. -/
lemma pure_variance (ha : a.Valid) :
    d.sample.E (fun z => (a.loc z).line.variation (a.loc z).line S.u S.v (a.pure S z)) ≤
    628/1000/(1-W.s₀)*E₂ (fair a.menu.P) S.D := by
  rw [E₂,ha.line,← d.sample.scale]
  exact d.sample.mono fun z => (ha.loc z).line_spread S

variable {C : A → ι × κ → ℂ}

/-- Transfer from the pure line center to the selected mixed center on average. -/
theorem from_pure (ha : a.Valid) (hc : a.Centers S C) :
    √(d.sample.E (fun z => N₂ (a.pure S z-C (d.addr z)))) ≤
    W.centerDrift t*(Menu.ledger S t).radius (t:=t) := by
  have e := d.sample.mono fun z => hc.line (d.addr z)
  rw [d.sample.scale,d.sample.scale] at e
  have hv : 0 ≤ W.centerDrift t := sqrt_nonneg _
  rw [Ledger.radius,← a.integrated S ha,← sqrt_sq hv,← sqrt_mul (sq_nonneg _)]
  exact sqrt_le_sqrt e

variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)

/-- Mean failure energy of the two local decoder placements. -/
def failureAt (d : Anchors A T L F) (i : A) (u : ι × κ → ℂ) :=
  (N₂ (Decoder.failL (P i) (d.ok i) *ᵥ u)+N₂ (Decoder.failR (Q i) (d.ok i) *ᵥ u))/2

/-- The first inequality of eq:target with measured loss instead of
twice the mean loss. The factor two is already in wp and wj. -/
def DecoderLoss (C : A → ι × κ → ℂ) :=
  ∀ i, failureAt P Q d i (C i) ≤ (a.atAddr i).jointCost S (C i)

/-- Charge both decoder placements on average to the measured mixture. -/
theorem failure_price (ha : a.Valid) (hc : a.Centers S C) (hp : a.DecoderLoss S P Q C) :
    d.sample.E (fun z => failureAt P Q d (d.addr z) (C (d.addr z))) ≤
    t.T*(Menu.ledger S t).mixed := by
  rw [← a.integrated S ha,← d.sample.scale]
  exact d.sample.mono fun z => (hp _).trans (hc.joint _)

end Sampler

end

/-! Dinur/paper/costreuse.tex, specializing the three-event argument to
the address and full marginals of the terminal sampler (sec:reuse). -/
set_option maxHeartbeats 400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler

variable (a : Sampler d X R)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)
open Real

variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)
variable {C : A → ι × κ → ℂ}

/-- Charge the sum of the two oriented decoder failure masses. -/
theorem both_failures (ha : a.Valid) (hc : a.Centers S C) (hp : a.DecoderLoss S P Q C) :
    a.two.E (fun z => N₂ (d.missL P z.1 *ᵥ C (d.addr z.1)))+
    a.two.E (fun z => N₂ (d.missR Q (d.back z.1) *ᵥ C (d.addr (d.back z.1)))) ≤
      2*t.T*(Menu.ledger S t).mixed := by
  have h := a.failure_price S P Q ha hc hp
  rw [a.two_addr (fun i => N₂ (d.missL P i *ᵥ C (d.addr i))),
    a.two_back (fun i => N₂ (d.missR Q i *ᵥ C (d.addr i)))]
  simp only [failureAt,div_eq_mul_inv,d.sample.scale',d.sample.add] at h
  unfold Anchors.missL Anchors.missR
  linarith only [h]

variable [Fintype F] [DecidableEq F]

omit [Nonempty X] in
/-- At a common vector both failures and successful disagreement cover the address gap. -/
theorem cover_three (hs : d.Sound) (u : ι × κ → ℂ) :
    W.γ*N₂ u ≤ a.two.E (fun z => N₂ (d.missL P z.1 *ᵥ u))+
      a.two.E (fun z => N₂ (d.missR Q (d.back z.1) *ᵥ u))+
      a.two.E (fun z => N₂ (d.mismatch P Q z.1 *ᵥ u)) := by
  rw [← a.two.add,← a.two.add]
  exact (hs _ _ P Q u).trans_eq (a.two_addr (d.score P Q u)).symm

/-- Local success comparison on the sampled full vectors. -/
def compared (z : T × R × R) := N₂ (d.mismatch P Q z.1 *ᵥ
  ((1/2:ℝ) • (S.u (a.crossPair z).1+S.v (a.crossPair z).2)))

/-- Reduction to the transcript, decoder failure and two-success estimates. -/
theorem detect (hs : d.Sound) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) {r y : ℝ} (ht : (Menu.ledger S t).Transcript t r y)
    (hu : a.two.E (a.compared S P Q) ≤ (2*r+√(t.TB*(Menu.ledger S t).B))^2) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) := by
  exact a.margins.detection (T:=T × R × R) (t:=t) (l:=fun z => a.loc z.1)
    (r:=fun z => a.loc (d.back z.1)) (Menu.ledger S t) S.u S.v
    (fun z : T × R × R => d.missL P z.1) (fun z : T × R × R => d.missR Q (d.back z.1))
    (fun z : T × R × R => d.mismatch P Q z.1)
    (fun z : T × R × R => C (d.addr z.1)) (fun z : T × R × R => C (d.addr (d.back z.1)))
    (fun z : T × R × R => Decoder.left_orth (P (d.addr z.1)) (d.ok (d.addr z.1)))
    (fun z : T × R × R => Decoder.right_orth (Q (d.addr (d.back z.1))) (d.ok (d.addr (d.back z.1))))
    (fun z : T × R × R => Stack.mismatch_orth (P (d.addr z.1)) (Q (d.addr (d.back z.1)))
      (d.ok (d.addr z.1)) (d.ok (d.addr (d.back z.1))) (d.start z.1) (d.start (d.back z.1)))
    (fun z : T × R × R => hc.move (d.addr z.1)) (fun z : T × R × R => hc.move (d.addr (d.back z.1)))
    ht (a.cover_three P Q hs (Menu.center S)) (a.both_failures S P Q ha hc hp) hu

end Sampler

end MIPStar.GapFormal.ScalePrice
