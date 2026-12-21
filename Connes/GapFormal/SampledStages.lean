import Connes.GapFormal.SamplerDetection

/-! Dinur/paper/costdirect.tex, a full transcript measured against
the successful decoder in either placement (sec:direct). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

/-- Truth comes from a fixed decoder label, tell from the full answer. Both can depend on all the
challenge data. -/
structure Claims (d : Anchors A T L F) (D R : Type) where
  tell : T → R → Fin 19 → D → F
  truth : T → R → Fin 19 → L → F
  first : ∀ i r, truth i r 0 = d.start i

namespace Sampler
variable (a : Sampler d X R)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)

open Real
variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)

variable [Fintype F] [DecidableEq F] (c : Claims d D R)

/-- Full player on the left. -/
def trackL (i : T) (r : R) : PathMass 18 :=
  PathMass.measured (d.ok (d.addr i)) (c.tell i r) (c.truth i r)
    (S.P (a.full i r)).toProjectors (HS.flipped (Q (d.addr i)))
    (HS.rect (S.u (a.full i r)))

/-- Full player on the right. -/
def trackR (i : T) (r : R) : PathMass 18 :=
  PathMass.measured (d.ok (d.addr i)) (c.tell i r) (c.truth i r)
    (S.Q (a.full i r)).toProjectors (HS.flipped (P (d.addr i)))
    (HS.rect (S.v (a.full i r)))ᵀ

/-- Path masses averaged over the transcript and both physical orientations. -/
def paths := PathMass.average a.tape fun z =>
  PathMass.average coin fun o => if o then a.trackR S P c z.1 z.2 else a.trackL S Q c z.1 z.2

omit [Fintype F] in
/-- Each claim error averages the two oriented errors. -/
lemma path_bad (i : Fin 19) :
    (a.paths S P Q c).bad i =
      (a.tape.E (fun z => (a.trackL S Q c z.1 z.2).bad i)+
       a.tape.E (fun z => (a.trackR S P c z.1 z.2).bad i))/2 := by
  simp only [paths,PathMass.average,coin_E,Bool.false_eq_true,if_false,if_true,
    div_eq_mul_inv,Draw.scale',Draw.add]

omit [Fintype F] in
/-- Each correction mass averages the two oriented corrections. -/
lemma path_edge (j : Fin 18) :
    (a.paths S P Q c).edge j =
      (a.tape.E (fun z => (a.trackL S Q c z.1 z.2).edge j)+
       a.tape.E (fun z => (a.trackR S P c z.1 z.2).edge j))/2 := by
  simp only [paths,PathMass.average,coin_E,Bool.false_eq_true,if_false,if_true,
    div_eq_mul_inv,Draw.scale',Draw.add]

end Sampler

end

/-! Dinur/paper/costdirect.tex, the two transfers to the initial
sum comparison B, on the actual full marginals (sec:direct). -/
section
set_option maxHeartbeats 450000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler

variable (a : Sampler d X R)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)
open Real

variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)
variable [Fintype F] [DecidableEq F] (c : Claims d D R)
open Stack

/-- Acceptance of the cross test requires equality of the initial claims. -/
def Initial (c : Claims d D R) (V : X → X → D → D → Bool) : Prop :=
  ∀ z b e, V (a.crossPair z).1 (a.crossPair z).2 b e →
    c.tell (d.back z.1) z.2.2 0 b = c.tell z.1 z.2.1 0 e

/-- Half the dual comparison cost of the two initial claims. -/
def crossTerm (z : T × R × R) :=
  Stack.dual S (a.crossPair z).1 (a.crossPair z).2
    (c.tell (d.back z.1) z.2.2 0) (c.tell z.1 z.2.1 0)/2

/-- Link successful decoder disagreement to the initial errors and their cross comparison. -/
theorem compare_first (z : T × R × R) :
    √(a.compared S P Q z) ≤ √((a.trackR S P c z.1 z.2.1).bad 0)+
      √(a.crossTerm S c z)+√((a.trackL S Q c (d.back z.1) z.2.2).bad 0) := by
  let H := predict (P (d.addr z.1)) (d.ok (d.addr z.1)) (d.start z.1)
  let K := predict (Q (d.addr (d.back z.1))) (d.ok (d.addr (d.back z.1))) (d.start (d.back z.1))
  let F' := readR (ι:=ι) (S.Q (a.crossPair z).2) (c.tell z.1 z.2.1 0)
  let G' := readL (κ:=κ) (S.P (a.crossPair z).1) (c.tell (d.back z.1) z.2.2 0)
  let v := S.v (a.crossPair z).2
  let u := S.u (a.crossPair z).1
  have h := two_success H.onLeft K.onRight v u F' G' (tensor_across H K)
    (readR_S ..) (readL_S ..) (tensor_across _ _) (tensor_across _ _)
  rw [add_comm v u,dist_symm F' G' v u (reads _ _ _ _).symm] at h
  simp only [trackL,trackR,PathMass.measured,c.first,HS.fail_left,HS.fail_right,
    Stack.mismatch,all_labels]
  exact h

omit [Fintype L] in
/-- Pay the average initial comparison using the cross entry of the ledger. -/
theorem cross_mean (h : a.Initial c V) :
    a.two.E (a.crossTerm S c) ≤ t.TB*(Menu.ledger S t).B := by
  rw [← a.cross_fee S,← a.two.scale]
  exact a.two.mono fun z =>
    Stack.cross f S (a.crossPair z).1 (a.crossPair z).2
      (c.tell (d.back z.1) z.2.2 0) (c.tell z.1 z.2.1 0) (h z)

/-- Bound mean successful mismatch by the trajectory radius and the cross price. -/
theorem success_bar (h : a.Initial c V) :
    a.two.E (a.compared S P Q) ≤
    (2*(a.paths S P Q c).radius+√(t.TB*(Menu.ledger S t).B))^2 := by
  refine mean_success a.two (d:=a.crossTerm S c)
    (fun z => (a.trackR S P c z.1 z.2.1).bad_nn 0)
    (fun z => (a.trackL S Q c (d.back z.1) z.2.2).bad_nn 0)
    (fun z => div_nonneg (Stack.dist_nn _ _ _ _) (by norm_num))
    (fun z => sq_nonnegative _) (sqrt_nonneg _) ?_ (a.cross_mean S c h)
    (a.compare_first S P Q c)
  rw [a.two_first (fun i r => (a.trackR S P c i r).bad 0),
    a.two_second (fun i r => (a.trackL S Q c i r).bad 0),add_comm,← path_bad]
  exact (a.paths S P Q c).covered 0

end Sampler
end

/-! Dinur/paper/costdirect.tex eq:Efull. Disintegrate once at every
possible visible prefix. The full marginal stays unchanged. -/
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

namespace Sampler

variable (a : Sampler d X R)

section
open Real

variable [DecidableEq F] (c : Claims d D R) (V : X → X → D → D → Bool)

/-- A description of how the packed answers are read. U holds the past challenges, Z the rest, H
the unrevealed hash. M is a polynomial. -/
structure PrefixRules (M U Z H B : Type) [Fintype U] [Fintype Z] [Fintype H]
    [DecidableEq B] where
  past : Draw U
  future : Draw Z
  key : Draw H
  join : Fin 18 → U → Z × H → R
  law : ∀ j g, past.E (fun u => (future.product key).E fun z =>
    g (join j u z)) = a.data.E g
  prev : T → Fin 18 → U → X
  same : ∀ i j u z, a.short i (join j u z) j = prev i j u
  total : M → F
  eval : Fin 18 → Z → M → F
  tag : H → M → B
  roots : ∀ j, HS.Collision future (eval j) W.rootError
  list : HS.Collision key tag W.collision
  report : T → Fin 18 → U → D → M
  trueP : T → Fin 18 → U → L → M
  inEq : ∀ i j u z, c.truth i (join j u z) j.castSucc = fun l => total (trueP i j u l)
  outEq : ∀ i j u z, c.truth i (join j u z) j.succ = fun l => eval j z.1 (trueP i j u l)
  readHash : T → R → Fin 18 → D → B
  matched : ∀ i j u z x y, V (a.full i (join j u z)) (prev i j u) x y →
    ((c.tell i (join j u z) j.castSucc x,c.tell i (join j u z) j.succ x),
      readHash i (join j u z) j x) =
      HS.jointLabel (HS.fields total (eval j)) tag z (report i j u y)
  opposite : ∀ i j u z x y, V (prev i j u) (a.full i (join j u z)) y x →
    HS.jointLabel (HS.fields total (eval j)) tag z (report i j u y) =
    ((c.tell i (join j u z) j.castSucc x,c.tell i (join j u z) j.succ x),
      readHash i (join j u z) j x)

/-- The homogeneous two-term bound is stable under arbitrary mixtures. -/
structure StageBound (T x y b : ℝ) : Prop where
  xn : 0 ≤ x
  yn : 0 ≤ y
  price : √b ≤ W.stageFee T*√x+√W.rootError*√y

namespace StageBound

/-- Average compatible stage bounds over a finite draw. -/
theorem mean {K : Type} [Fintype K] (p : Draw K) {T : ℝ} {x y b : K → ℝ}
    (h : ∀ z, StageBound T (x z) (y z) (b z)) : StageBound T (p.E x) (p.E y) (p.E b) :=
  ⟨p.nn (fun z => (h z).xn),p.nn (fun z => (h z).yn),
    two_prices p (W.stageFee_nn _) (sqrt_nonneg _) (fun z => (h z).xn)
      (fun z => (h z).yn) (fun z => (h z).price)⟩

/-- Combine the two physical orientations of a stage with equal weights. -/
theorem half {T x y b v w u : ℝ} (h : StageBound T x y b) (g : StageBound T v w u) :
    StageBound T ((x+v)/2) ((y+w)/2) ((b+u)/2) := by
  have e := mean coin (T:=T) (x:=fun o => if o then v else x)
    (y:=fun o => if o then w else y) (b:=fun o => if o then u else b)
    (by intro o; cases o; exact h; exact g)
  simpa only [coin_E,Bool.false_eq_true,if_false,if_true] using e

end StageBound

end

/-! Pay for an actual correction
by a full vs polynomial test, in each physical orientation. -/
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)
open Real

variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)
variable [Fintype F] [DecidableEq F] (c : Claims d D R)
variable {M U Z H B : Type} [Fintype M] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq M] [DecidableEq B]
variable (h : a.PrefixRules c V M U Z H B)

namespace PrefixRules
/-- Incoming claim, outgoing claim and tag extracted from a full reply. -/
def triple (i : T) (j : Fin 18) (u : U) (z : Z × H) (x : D) :=
  ((c.tell i (h.join j u z) j.castSucc x,c.tell i (h.join j u z) j.succ x),
    h.readHash i (h.join j u z) j x)

/-- Read the same three fields from a short polynomial reply. -/
def read (i : T) (j : Fin 18) (u : U) (z : Z × H) (y : D) :=
  HS.jointLabel (HS.fields h.total (h.eval j)) h.tag z (h.report i j u y)

end PrefixRules

/-- Stage payment when the full prompt is on the left. -/
def billL (i : T) (r : R) (j : Fin 18) :=
  HS.stageBill f S (a.full i r) (a.short i r j)

/-- Prove the conditional stage bound with the full prompt on the left. -/
theorem hiddenL (sep : Signal.Separate S) (i : T) (j : Fin 18) (u : U) :
    StageBound f.TK
      ((h.future.product h.key).E fun z => a.billL S i (h.join j u z) j)
      ((h.future.product h.key).E fun z => (a.trackL S Q c i (h.join j u z)).bad j.castSucc)
      ((h.future.product h.key).E fun z => (a.trackL S Q c i (h.join j u z)).edge j) := by
  refine ⟨Draw.nn _ (fun z => HS.bill_nn ..),Draw.nn _ (fun z => PathMass.bad_nn ..),?_⟩
  let x := fun z => a.full i (h.join j u z)
  let y := h.prev i j u
  have e := HS.Collision.prefix_estimate h.total (h.eval j) (d.ok (d.addr i))
    (h.trueP i j u) (HS.flipped (Q (d.addr i)))
    (HS.flipped (HS.coarse (S.Q y).toProjectors (h.report i j u)))
    (fun z => (S.P (x z)).toProjectors) (PrefixRules.triple a c h i j u)
    (fun z => (HS.rect (S.u (x z)))) (HS.rect (S.v y))
    (f.short.funds.pos.trans f.short.funds.cost).le
    (fun z => a.billL S i (h.join j u z) j) (h.roots j) h.list (by
      intro z
      simp only [HS.report_eq,billL,h.same]
      exact HS.full_left f S (x z) y (PrefixRules.triple a c h i j u z)
        (PrefixRules.read a c h i j u z)
        sep (fun b e => h.matched i j u z b e))
  simpa only [trackL,PathMass.measured,HS.correction,h.inEq,h.outEq,
    PrefixRules.triple,x] using e

/-- Stage payment when the full prompt is on the right. -/
def billR (i : T) (r : R) (j : Fin 18) :=
  HS.stageBill f S (a.short i r j) (a.full i r)

/-- Prove the conditional stage bound with the full prompt on the right. -/
theorem hiddenR (sep : Signal.Separate S) (i : T) (j : Fin 18) (u : U) :
    StageBound f.TK
      ((h.future.product h.key).E fun z => a.billR S i (h.join j u z) j)
      ((h.future.product h.key).E fun z => (a.trackR S P c i (h.join j u z)).bad j.castSucc)
      ((h.future.product h.key).E fun z => (a.trackR S P c i (h.join j u z)).edge j) := by
  refine ⟨Draw.nn _ (fun z => HS.bill_nn ..),Draw.nn _ (fun z => PathMass.bad_nn ..),?_⟩
  let x := fun z => a.full i (h.join j u z)
  let y := h.prev i j u
  have e := HS.Collision.prefix_estimate h.total (h.eval j) (d.ok (d.addr i))
    (h.trueP i j u) (HS.flipped (P (d.addr i)))
    (HS.flipped (HS.coarse (S.P y).toProjectors (h.report i j u)))
    (fun z => (S.Q (x z)).toProjectors) (PrefixRules.triple a c h i j u)
    (fun z => (HS.rect (S.v (x z)))ᵀ) (HS.rect (S.u y))ᵀ
    (f.short.funds.pos.trans f.short.funds.cost).le
    (fun z => a.billR S i (h.join j u z) j) (h.roots j) h.list (by
      intro z
      simp only [HS.report_eq,billR,h.same]
      exact HS.full_right f S y (x z) (PrefixRules.read a c h i j u z)
        (PrefixRules.triple a c h i j u z)
        sep (fun b e => h.opposite i j u z e b))
  simpa only [trackR,PathMass.measured,HS.correction,h.inEq,h.outEq,
    PrefixRules.triple,x] using e

/-! Integrate the packed prefix
tests and close the transcript conditional on the final point test. -/

omit [Fintype D] [Fintype B] [Fintype M] [DecidableEq M] [Fintype L] [Fintype F] [Nonempty X] in
include h in
/-- Average each conditional stage estimate over the full transcript law. -/
theorem price_law (x y b : T → R → ℝ) (k : ℝ) (j : Fin 18)
    (g : ∀ i u, StageBound k
      ((h.future.product h.key).E fun z => x i (h.join j u z))
      ((h.future.product h.key).E fun z => y i (h.join j u z))
      ((h.future.product h.key).E fun z => b i (h.join j u z))) :
    StageBound k (a.tape.E fun z => x z.1 z.2) (a.tape.E fun z => y z.1 z.2)
      (a.tape.E fun z => b z.1 z.2) := by
  simp only [tape,Draw.product_E]
  refine StageBound.mean d.sample fun i => ?_
  rw [← h.law j (x i),← h.law j (y i),← h.law j (b i)]
  exact StageBound.mean h.past (g i)

/-- Mean payment at a fixed prefix in the two physical placements. -/
def inspection (j : Fin 18) :=
  (a.tape.E (fun z => a.billL S z.1 z.2 j)+a.tape.E (fun z => a.billR S z.1 z.2 j))/2

omit [Fintype L] [Fintype F] [DecidableEq F] in
/-- Uniform stage averaging recovers the C entry of the ledger. -/
lemma inspections : stages.E (a.inspection S) = (Menu.ledger S t).C := by
  rw [← a.stage_fee S,fair_E]
  change _ = (a.inspectStage.E _ + a.inspectStage.E _)/2
  unfold inspection
  simp only [inspectStage,Draw.map_E,Draw.product_E,div_eq_mul_inv,
    Draw.scale',Draw.add]
  rw [stages.flip a.tape,stages.flip a.tape]
  rfl

include h
/-- Pay for one correction using the corresponding incoming error and inspection charge. -/
theorem paid_stage (sep : Signal.Separate S) (j : Fin 18) :
    StageBound f.TK (a.inspection S j) ((a.paths S P Q c).bad j.castSucc)
      ((a.paths S P Q c).edge j) := by
  rw [path_bad,path_edge]
  exact StageBound.half
    (a.price_law c h (fun i r => a.billL S i r j)
      (fun i r => (a.trackL S Q c i r).bad j.castSucc)
      (fun i r => (a.trackL S Q c i r).edge j) f.TK j
      (fun i u => a.hiddenL S Q c h sep i j u))
    (a.price_law c h (fun i r => a.billR S i r j)
      (fun i r => (a.trackR S P c i r).bad j.castSucc)
      (fun i r => (a.trackR S P c i r).edge j) f.TK j
      (fun i u => a.hiddenR S P c h sep i j u))

/-- Sum the stage payments to control the entire trajectory. -/
theorem full_transcript (g : Tuning f) (sep : Signal.Separate S)
    (hl : (a.paths S P Q c).finalMass ≤ ((Menu.ledger S t).last t)^2) :
    (Menu.ledger S t).Transcript t (a.paths S P Q c).radius (√(a.paths S P Q c).edges) :=
  (a.paths S P Q c).transcript g _ stages (a.inspection S)
    (fun j => (a.paths S P Q c).bad j.castSucc) (a.paths S P Q c).edge
    (fun j => (a.paid_stage S P Q c h sep j).xn) (fun j => (a.paths S P Q c).bad_nn j.castSucc)
    (a.inspections S) rfl rfl hl (fun j => (a.paid_stage S P Q c h sep j).price)

/-- Combine a last-claim bound with transcript and decoder prices to obtain detection. -/
theorem from_last {C : A → ι × κ → ℂ} (g : Tuning f) (sep : Signal.Separate S)
    (hs : d.Sound) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (hi : a.Initial c V)
    (hl : (a.paths S P Q c).finalMass ≤ ((Menu.ledger S t).last t)^2) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) :=
  a.detect S P Q hs ha hc hp (a.full_transcript S P Q c h g sep hl) (a.success_bar S P Q c hi)

end Sampler

end MIPStar.GapFormal.ScalePrice
