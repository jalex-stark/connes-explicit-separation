import Connes.GapFormal.SampledStages

/-! Dinur/paper/costdirect.tex, last claim on the full vector. Couple
the P test and the A test by an independent second line at the same point (sec:direct). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {A T L F X D R : Type} [Fintype T] [Fintype X] [Fintype D] [Fintype R]
  {d : Anchors A T L F}

section

namespace Sampler
variable (a : Sampler d X R)

/-- Anchor, continuation, two sampled lines and their orientation. -/
abbrev Exam (T R X : Type) := T × R × X × X × Bool

/-- First line inspected against the full answer. Second line auxiliary. The coin is true if the
full player is on the right. -/
def exam : Draw (Exam T R X) :=
  a.tape.bind fun z => ((a.through z.1 z.2).product
    ((a.through z.1 z.2).product coin)).map fun p => (z.1,z.2,p)

/-- Evaluate the endpoint experiment by both coin choices on a common tape. -/
lemma exam_E (v : Exam T R X → ℝ) :
    a.exam.E v = a.tape.E fun z => (a.through z.1 z.2).E fun x =>
    (a.through z.1 z.2).E fun y =>
    (v (z.1,z.2,x,y,false)+v (z.1,z.2,x,y,true))/2 := by
  simp only [exam,Draw.bind_E,Draw.map_E,Draw.product_E,coin_E]

/-- Read an observable of the designated line by averaging away the second line. -/
lemma by_line (b e : T → R → X → ℝ) :
    a.exam.E (fun z => if z.2.2.2.2 then e z.1 z.2.1 z.2.2.1 else b z.1 z.2.1 z.2.2.1) =
    a.tape.E (fun z => (a.through z.1 z.2).E fun x => (b z.1 z.2 x+e z.1 z.2 x)/2) := by
  simp only [exam_E,Bool.false_eq_true,if_false,if_true,Draw.const]

/-- Read an observable of the auxiliary line by averaging away the first line. -/
lemma by_extra (b e : T → R → X → ℝ) :
    a.exam.E (fun z =>
      if z.2.2.2.2 then e z.1 z.2.1 z.2.2.2.1 else b z.1 z.2.1 z.2.2.2.1) =
    d.sample.E (fun i => a.data.E fun r =>
      (a.through i r).E fun x => (b i r x+e i r x)/2) := by
  simp only [exam_E,Bool.false_eq_true,if_false,if_true,Draw.const,tape,Draw.product_E]

/-- The line and full prompt have exactly the observed A law. -/
lemma by_both (v : X → X → ℝ) :
    a.exam.E (fun z => if z.2.2.2.2 then v z.2.2.1 (a.full z.1 z.2.1)
      else v (a.full z.1 z.2.1) z.2.2.1) = E₂ (fair a.menu.A) v := by
  rw [a.by_line (fun i r x => v (a.full i r) x) (fun i r x => v x (a.full i r))]
  simp only [E₂,fair_E,menu,inspectLine,Draw.bind_E,Draw.map_E,div_eq_mul_inv,
    Draw.scale',Draw.add]
  rw [add_comm]
  rfl

/-- The legal placements of the last-point comparison. The first coordinate of the point is the
parameter, so reading uses no line index. -/
structure PointTest (c : Claims d D R) (V : X → X → D → D → Bool) where
  value : T → R → D → F
  law : ∀ i (v : X → X → ℝ), a.data.E (fun r => (a.through i r).E fun x =>
    (a.through i r).E fun y => v x y) = (a.loc i).P.E fun z => v z.1 z.2
  pair : ∀ i r x y, (a.through i r).w x ≠ 0 → (a.through i r).w y ≠ 0 →
    ∀ b e, V x y b e → value i r b = value i r e
  check : ∀ i r x, (a.through i r).w x ≠ 0 →
    ∀ b e, V x (a.full i r) b e → value i r b = c.tell i r (Fin.last 18) e
  reverse : ∀ i r x, (a.through i r).w x ≠ 0 →
    ∀ b e, V (a.full i r) x b e → c.tell i r (Fin.last 18) b = value i r e

end Sampler

namespace DrawCost
/-- An inequality on the support suffices for comparison of expectations. -/
theorem on_support {K : Type} [Fintype K] (p : Draw K) {f g : K → ℝ}
    (h : ∀ x, p.w x ≠ 0 → f x ≤ g x) : p.E f ≤ p.E g := by
  refine sum_le_sum fun x _ => ?_
  by_cases e : p.w x = 0
  · simp only [e,zero_mul,le_refl]
  · exact mul_le_mul_of_nonneg_left (h x e) (p.pos x)
end DrawCost

end

/-! Dinur/paper/costdirect.tex, the five terms of the endpoint estimate
evaluated on a common sample. No compatibility of the two lines is
required for the pointwise triangle inequality (sec:direct). -/
namespace Sampler

variable (a : Sampler d X R)
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  {V : X → X → D → D → Bool} (S : Exposure (a.menu.game V q hq) f.price ι κ)
open Real

variable [Fintype L] (P : A → Projectors L ι) (Q : A → Projectors L κ)

section
variable [Fintype F] [DecidableEq F] (c : Claims d D R)
open Stack

variable (p : a.PointTest c V)

/-- Final claim error in the selected orientation. -/
def terminal (z : Exam T R X) :=
  if z.2.2.2.2 then (a.trackR S P c z.1 z.2.1).bad (Fin.last 18)
  else (a.trackL S Q c z.1 z.2.1).bad (Fin.last 18)

/-- Disagreement between a successful left decoder and the right line readout. -/
def extraL (i : T) (r : R) (y : X) (u : ι × κ → ℂ) :=
  N₂ (Stack.mismatch (P (d.addr i)) (S.Q y).toProjectors (d.ok (d.addr i))
    (fun _ => true) (c.truth i r (Fin.last 18)) (p.value i r) *ᵥ u)

/-- Disagreement between the left line readout and a successful right decoder. -/
def extraR (i : T) (r : R) (y : X) (u : ι × κ → ℂ) :=
  N₂ (Stack.mismatch (S.P y).toProjectors (Q (d.addr i)) (fun _ => true)
    (d.ok (d.addr i)) (p.value i r) (c.truth i r (Fin.last 18)) *ᵥ u)

/-- Decoder comparison with the additional line at the pure midpoint. -/
def auxiliary (z : Exam T R X) :=
  if z.2.2.2.2 then a.extraL S P c p z.1 z.2.1 z.2.2.2.1 (a.pure S z.1)
  else a.extraR S Q c p z.1 z.2.1 z.2.2.2.1 (a.pure S z.1)

/-- Mismatch of the two line evaluations at their common point. -/
def meeting (i : T) (r : R) (x y : X) :=
  N₂ (Stack.miss (readL (S.P x) (p.value i r)) (readR (S.Q y) (p.value i r)) *ᵥ a.pure S i)

/-- Line mismatch with the sampled physical ordering. -/
def second (z : Exam T R X) :=
  if z.2.2.2.2 then a.meeting S c p z.1 z.2.1 z.2.2.1 z.2.2.2.1
  else a.meeting S c p z.1 z.2.1 z.2.2.2.1 z.2.2.1

/-- Change from the pure midpoint to the selected line vector. -/
def displacement (z : Exam T R X) :=
  if z.2.2.2.2 then N₂ (a.pure S z.1-S.u z.2.2.1)
  else N₂ (a.pure S z.1-S.v z.2.2.1)

/-- Half the dual distance between line evaluation and the final claim. -/
def fourth (z : Exam T R X) :=
  if z.2.2.2.2 then Stack.dual S z.2.2.1 (a.full z.1 z.2.1)
    (p.value z.1 z.2.1) (c.tell z.1 z.2.1 (Fin.last 18))/2
  else Stack.dual S (a.full z.1 z.2.1) z.2.2.1
    (c.tell z.1 z.2.1 (Fin.last 18)) (p.value z.1 z.2.1)/2

/-- Squared distance between the two exposed prompt vectors. -/
def fifth (z : Exam T R X) :=
  if z.2.2.2.2 then N₂ (S.u z.2.2.1-S.v (a.full z.1 z.2.1))
  else N₂ (S.u (a.full z.1 z.2.1)-S.v z.2.2.1)

omit [Fintype F] in
/-- The selected final error mass is nonnegative. -/
lemma terminal_nn (z) : 0 ≤ a.terminal S P Q c z := by
  unfold terminal
  split <;> exact PathMass.bad_nn ..

/-- All five terms in the endpoint estimate are nonnegative. -/
lemma terms_nn (z) :
    0 ≤ a.auxiliary S P Q c p z ∧ 0 ≤ a.second S c p z ∧
    0 ≤ a.displacement S z ∧ 0 ≤ a.fourth S c p z ∧ 0 ≤ a.fifth S z := by
  simp only [auxiliary,second,displacement,fourth,fifth]
  split <;> refine ⟨sq_nonnegative _,sq_nonnegative _,sq_nonnegative _,
    div_nonneg (dist_nn ..) (by norm_num),sq_nonnegative _⟩

omit [Fintype F] in
/-- The averaged final error equals the last entry of the measured path. -/
theorem terminal_eq :
    a.exam.E (a.terminal S P Q c) = (a.paths S P Q c).finalMass := by
  unfold terminal PathMass.finalMass
  simp only [exam_E,Bool.false_eq_true,if_false,if_true,Draw.const,path_bad,
    div_eq_mul_inv,Draw.scale',Draw.add]

end

/-! Dinur/paper/costdirect.tex. Transfer decoder failure from the
displaced center to the midpoint of the two line means (sec:direct). -/
section
open Stack

omit [DecidableEq ι] in
/-- A projected norm changes by at most the distance between the two vectors. -/
lemma orth_drift {J : Op ι} (h : Orth J) (u v : ι → ℂ) :
    √(N₂ (J *ᵥ u)) ≤ √(N₂ (J *ᵥ v))+√(N₂ (u-v)) := by
  have e := vector_add (J *ᵥ v) (J *ᵥ (u-v))
  rw [← mulVec_add,add_comm v,sub_add_cancel] at e
  exact (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans
    (add_le_add_right (sqrt_le_sqrt (h.contract _)) _)

omit [Nonempty X] in
/-- The mean decoder failure mass is nonnegative. -/
lemma fail_pos (i : A) (u) : 0 ≤ failureAt P Q d i u :=
  div_nonneg (add_nonneg (sq_nonnegative _) (sq_nonnegative _)) (by norm_num)

omit [Nonempty X] in
/-- The root mean failure changes by at most the vector displacement. -/
lemma fail_move (i : A) (u v) :
    √(failureAt P Q d i u) ≤ √(failureAt P Q d i v)+√(N₂ (u-v)) := by
  let J : Bool → Op (ι × κ) := fun o =>
    if o then Decoder.failR (Q i) (d.ok i) else Decoder.failL (P i) (d.ok i)
  have e (o) : Orth (J o) := by
    cases o
    · exact Decoder.left_orth _ _
    · exact Decoder.right_orth _ _
  have h := coin.lift_add (f:=fun o => N₂ (J o *ᵥ u))
    (u:=fun o => N₂ (J o *ᵥ v)) (v:=fun _ => N₂ (u-v))
    (fun o => orth_drift (e o) u v) (fun _ => sq_nonnegative _) (fun _ => sq_nonnegative _)
  rw [coin.const] at h
  simpa only [coin_E,J,Bool.false_eq_true,if_false,if_true,failureAt] using h

/-- Transfer the failure price from the displaced center to the pure line midpoint. -/
theorem pure_failure {C : A → ι × κ → ℂ} (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) :
    √(d.sample.E (fun i => failureAt P Q d (d.addr i) (a.pure S i))) ≤
    (1+W.centerDrift t)*(Menu.ledger S t).radius (t:=t) := by
  have e := d.sample.lift_add (fun i => fail_move P Q (d:=d) (d.addr i)
    (a.pure S i) (C (d.addr i))) (fun _ => fail_pos ..) (fun _ => sq_nonnegative _)
  rw [add_mul,one_mul]
  exact e.trans (add_le_add (sqrt_le_sqrt (a.failure_price S P Q ha hc hp))
    (a.from_pure S ha hc))

end

/-! Opposite endpoint readouts are a
coarsening of the comparison required on the P test (sec:direct). -/
variable [Fintype F] [DecidableEq F] (c : Claims d D R)
open Stack

variable (p : a.PointTest c V)

section

omit [Fintype L] in
/-- Disagreeing line evaluations force rejection of the line comparison. -/
lemma meeting_cost (i : T) (r : R) (x y : X) (hx : (a.through i r).w x ≠ 0)
    (hy : (a.through i r).w y ≠ 0) :
    a.meeting S c p i r x y ≤ rejectAt S (a.pure S i) x y := by
  rw [meeting,read_miss]
  exact restrict_event (S.P x) (S.Q y) _ (good:=V x y)
    (fun b e h => by simp [p.pair i r x y hx hy b e h]) _

omit [Fintype L] in
/-- The conditional pure line budget covers both orders of the meeting test. -/
lemma opposite_price (ha : a.Valid) (i : T) :
    a.data.E (fun r => (a.through i r).E fun x => (a.through i r).E fun y =>
      (a.meeting S c p i r y x+a.meeting S c p i r x y)/2) ≤ (a.loc i).lineBill S := by
  refine le_trans ?_ ((ha.loc i).pure S)
  let v := rejectAt S (a.pure S i)
  change _ ≤ (a.loc i).P.E fun z => v z.1 z.2
  have e := p.law i (fun x y => (v y x+v x y)/2)
  have h := ha.swap (d.addr i) (fun z => v z.1 z.2)
  change (a.loc i).P.E (fun z => v z.2 z.1) = (a.loc i).P.E (fun z => v z.1 z.2) at h
  conv_rhs at e =>
    rw [show (fun z : X × X => (v z.2 z.1+v z.1 z.2)/2) =
      (fun z => (v z.2 z.1+v z.1 z.2)*2⁻¹) from funext fun _ => div_eq_mul_inv ..,
      Draw.scale',Draw.add,h,← div_eq_mul_inv,add_self_div_two]
  rw [← e]
  refine a.data.mono fun r => DrawCost.on_support _ fun x hx =>
    DrawCost.on_support _ fun y hy => div_le_div_of_nonneg_right ?_ (by norm_num)
  exact add_le_add (a.meeting_cost S c p i r y x hy hx) (a.meeting_cost S c p i r x y hx hy)

omit [Fintype L] in
/-- Average the meeting error into the physical two-line payment. -/
theorem second_price (ha : a.Valid) :
    a.exam.E (a.second S c p) ≤
    (1+1/(f.tp-1))*E₂ (fair a.menu.P) (Signal.loss S)+f.TP*E₂ (fair a.menu.P) S.D := by
  rw [← a.pure_fee S ha,a.exam_E,tape,Draw.product_E]
  exact d.sample.mono (a.opposite_price S c p ha)

end

/-! Integrate eq:cutoff of costdecode.tex
at the ordinary line midpoint. This is the only decoder input used
for the final endpoint beyond the failure estimate. -/

/-- Average decoder and auxiliary line disagreement at one address and vector. -/
def extraAt (i : T) (u : ι × κ → ℂ) :=
  a.data.E fun r => (a.through i r).E fun y =>
    (a.extraR S Q c p i r y u+a.extraL S P c p i r y u)/2

/-- The local auxiliary disagreement is nonnegative. -/
lemma extra_pos (i) (u) : 0 ≤ a.extraAt S P Q c p i u :=
  a.data.nn fun r => (a.through i r).nn fun y =>
    div_nonneg (add_nonneg (sq_nonnegative _) (sq_nonnegative _)) (by norm_num)

/-- Rewrite the auxiliary experiment as an address average at the pure midpoint. -/
lemma extra_eq :
    a.exam.E (a.auxiliary S P Q c p) =
    d.sample.E fun i => a.extraAt S P Q c p i (a.pure S i) :=
  a.by_extra (fun i r y => a.extraR S Q c p i r y (a.pure S i))
    (fun i r y => a.extraL S P c p i r y (a.pure S i))

/-- Decoder cutoff on the coarsened endpoint. The P loss upper bounds scalar disagreement on any
vector. -/
def Cutoff := ∀ i, let u := a.pure S i;
  (1-W.cutoff)*√(a.extraAt S P Q c p i u) ≤
  √2*W.lineCut*√((a.loc i).pointCost S u)+W.cutoff*√(failureAt P Q d (d.addr i) u)

/-- Integrate the decoder cutoff inequality at the ordinary line midpoint. -/
theorem cutoff_lift (h : a.Cutoff S P Q c p) :
    (1-W.cutoff)*√(a.exam.E (a.auxiliary S P Q c p)) ≤
    √2*W.lineCut*√(d.sample.E fun i => (a.loc i).pointCost S (a.pure S i))+
      W.cutoff*√(d.sample.E fun i => failureAt P Q d (d.addr i) (a.pure S i)) := by
  let x := fun i => a.extraAt S P Q c p i (a.pure S i)
  let y := fun i => (a.loc i).pointCost S (a.pure S i)
  let z := fun i => failureAt P Q d (d.addr i) (a.pure S i)
  have hv : 0 ≤ √2*W.lineCut := by unfold W.lineCut; positivity
  have hz := W.cutoff_range.1.le
  have hx := sub_nonneg.mpr W.cutoff_range.2.le
  have e := d.sample.rms_le (f:=fun i => (1-W.cutoff)*√(x i))
    (g:=fun i => √2*W.lineCut*√(y i)+W.cutoff*√(z i)) (fun i => by
      rw [abs_of_nonneg (mul_nonneg hx (sqrt_nonneg _))]
      exact h i)
  have e' := e.trans (d.sample.rms_add (fun i => √2*W.lineCut*√(y i))
    (fun i => W.cutoff*√(z i)))
  rw [d.sample.rms_scale hx,d.sample.rms_scale hv,d.sample.rms_scale hz,
    d.sample.rms_root (f:=x) (fun _ => extra_pos ..),
    d.sample.rms_root (f:=y) (fun _ => Draw.nn _ (fun _ => event_nn _ _ _ _)),
    d.sample.rms_root (f:=z) (fun _ => fail_pos ..)] at e'
  rw [a.extra_eq S P Q c p]
  exact e'

/-- Price the first endpoint term by line loss and the mixed radius. -/
theorem first_price {C : A → ι × κ → ℂ} (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (h : a.Cutoff S P Q c p) :
    (1-W.cutoff)*√(a.exam.E (a.auxiliary S P Q c p)) ≤
    √2*W.lineCut*√((1+1/(f.tp-1))*E₂ (fair a.menu.P) (Signal.loss S)+
      f.TP*E₂ (fair a.menu.P) S.D)+
      W.cutoff*((1+W.centerDrift t)*(Menu.ledger S t).radius (t:=t)) := by
  rw [← a.pure_fee S ha]
  exact (a.cutoff_lift S P Q c p h).trans (add_le_add
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (d.sample.mono fun i => (ha.loc i).pure S))
      (by unfold W.lineCut; positivity))
    (mul_le_mul_of_nonneg_left (a.pure_failure S P Q ha hc hp) W.cutoff_range.1.le))

/-! Dinur/paper/costdirect.tex, the last three endpoint terms.
Charge the actual line, its comparison and half the displacement (sec:direct). -/
section

omit [Fintype L] [Fintype F] [DecidableEq F] in
/-- Pay for the line vector shift by the two-line separation bound. -/
theorem shift_price (ha : a.Valid) :
    a.exam.E (a.displacement S) ≤ (628/1000)/(1-W.s₀)*E₂ (fair a.menu.P) S.D := by
  refine le_trans (le_of_eq ?_) (a.pure_variance S ha)
  unfold displacement
  rw [a.by_line (fun i _ x => N₂ (a.pure S i-S.v x))
    (fun i _ x => N₂ (a.pure S i-S.u x)),tape,Draw.product_E]
  refine d.sample.cong fun i => ?_
  rw [ha.throughLaw i (fun x => (N₂ (a.pure S i-S.v x)+N₂ (a.pure S i-S.u x))/2)]
  simp only [Draw.variation,Draw.spread,flip_sub (a.pure S i),div_eq_mul_inv,
    Draw.add,Draw.scale']
  rw [add_comm]

omit [Fintype L] in
/-- Use the A comparison and its image price to pay the dual term. -/
theorem fourth_price :
    a.exam.E (a.fourth S c p) ≤
      f.g*f.TA*E₂ (fair a.menu.A) (Signal.loss S)+
      max (628/1000) (f.TA/2)*E₂ (fair a.menu.A) S.D := by
  let v := fun x y => f.g*f.TA*Signal.loss S x y+max (628/1000) (f.TA/2)*S.D x y
  have ev : E₂ (fair a.menu.A) v =
      f.g*f.TA*E₂ (fair a.menu.A) (Signal.loss S)+
      max (628/1000) (f.TA/2)*E₂ (fair a.menu.A) S.D := by
    simp only [E₂,v,Draw.scale,Draw.add]
  rw [← ev,← a.by_both v]
  unfold fourth
  rw [a.by_line
    (fun i r x => Stack.dual S (a.full i r) x (c.tell i r (Fin.last 18)) (p.value i r)/2)
    (fun i r x => Stack.dual S x (a.full i r) (p.value i r) (c.tell i r (Fin.last 18))/2),
    a.by_line (fun i r x => v (a.full i r) x) (fun i r x => v x (a.full i r))]
  refine a.tape.mono fun z => DrawCost.on_support _ fun x hx =>
    div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · exact Stack.separate S _ _ _ _ (p.reverse z.1 z.2 x hx) f.last f.last_cost f.sep
  · exact Stack.separate S _ _ _ _ (p.check z.1 z.2 x hx) f.last f.last_cost f.sep

omit [Fintype L] [Fintype F] [DecidableEq F] in
/-- The separation estimate controls the remaining change of vectors on A. -/
theorem fifth_price :
    a.exam.E (a.fifth S) ≤ 1256/1000*E₂ (fair a.menu.A) S.D := by
  unfold fifth
  rw [a.by_both (fun x y => N₂ (S.u x-S.v y)),E₂,E₂,← Draw.scale]
  exact Draw.mono _ fun z => S.separation f.sep z.1 z.2

end

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
The line and the decoder on the same side need not commute. -/

/-- First compare on the line midpoint and full vector, then pay the movement to the actual line
(sec:direct). -/
theorem terminal_bound (z) :
    √(a.terminal S P Q c z) ≤ √(a.auxiliary S P Q c p z)+√(a.second S c p z)+
    (1/2+1/√2)*√(a.displacement S z)+√(a.fourth S c p z)+√(a.fifth S z)/2 := by
  rcases z with ⟨i,r,x,y,o⟩
  cases o
  · let H := predict (Q (d.addr i)) (d.ok (d.addr i)) (c.truth i r (Fin.last 18))
    let K := readL (κ:=κ) (S.P (a.full i r)) (c.tell i r (Fin.last 18))
    let B := readL (κ:=κ) (S.P y) (p.value i r)
    let E := readR (ι:=ι) (S.Q x) (p.value i r)
    have e := last_vector H.onRight K (S.v x) (S.u (a.full i r)) (a.pure S i) B E
      (readL_S ..) (readR_S ..) (readL_S ..) (tensor_across _ _).symm
      (tensor_across _ _).symm (reads _ _ _ _)
    rw [miss_symm H.onRight K (tensor_across _ _).symm,
      miss_symm H.onRight B (tensor_across _ _).symm,
      dist_symm E K _ _ (reads _ _ _ _).symm,flip_sub (S.v x) (S.u _)] at e
    simp only [terminal,auxiliary,extraR,second,meeting,displacement,fourth,fifth,
      Bool.false_eq_true,if_false,trackL,PathMass.measured,HS.fail_left,Stack.mismatch,all_labels]
    exact e
  · let H := predict (P (d.addr i)) (d.ok (d.addr i)) (c.truth i r (Fin.last 18))
    let K := readR (ι:=ι) (S.Q (a.full i r)) (c.tell i r (Fin.last 18))
    let B := readR (ι:=ι) (S.Q y) (p.value i r)
    let E := readL (κ:=κ) (S.P x) (p.value i r)
    have e := last_vector H.onLeft K (S.u x) (S.v (a.full i r)) (a.pure S i) B E
      (readR_S ..) (readL_S ..) (readR_S ..) (tensor_across _ _)
      (tensor_across _ _) (reads _ _ _ _).symm
    rw [miss_symm B E (reads _ _ _ _).symm] at e
    simp only [terminal,auxiliary,extraL,second,meeting,displacement,fourth,fifth,
      if_true,trackR,PathMass.measured,HS.fail_right,Stack.mismatch,all_labels]
    exact e

/-! Dinur/paper/costdirect.tex, eq:Efull and eq:twosquare. The full
direct estimate on the physical sampler from two decoder costs. -/
variable {C : A → ι × κ → ℂ}

/-- Pay the final path error by the square of the last-claim bound. -/
theorem last_claim (g : Tuning f) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (hu : a.Cutoff S P Q c p) :
    (a.paths S P Q c).finalMass ≤ ((Menu.ledger S t).last t)^2 := by
  rw [← a.terminal_eq S P Q c]
  exact g.last_mean _ a.exam (Lp:=E₂ (fair a.menu.P) (Signal.loss S))
    (Dp:=E₂ (fair a.menu.P) S.D) (La:=E₂ (fair a.menu.A) (Signal.loss S))
    (Da:=E₂ (fair a.menu.A) S.D)
    (Draw.nn _ fun _ => event_nn _ _ _ _) (Draw.nn _ fun _ => S.nonneg _ _)
    (Draw.nn _ fun _ => event_nn _ _ _ _) (Draw.nn _ fun _ => S.nonneg _ _)
    rfl rfl (a.terminal_nn S P Q c) (a.terms_nn S P Q c p)
    (a.first_price S P Q c p ha hc hp hu) (a.second_price S c p ha)
    (a.shift_price S ha) (a.fourth_price S c p) (a.fifth_price S)
    (a.terminal_bound S P Q c p)

variable {M U Z H B : Type} [Fintype M] [Fintype U] [Fintype Z] [Fintype H]
  [Fintype B] [DecidableEq M] [DecidableEq B]
/-- All three events use the same normalized trial law. -/
theorem all_comparisons (h : a.PrefixRules c V M U Z H B) (g : Tuning f)
    (sep : Signal.Separate S) (hs : d.Sound) (ha : a.Valid) (hc : a.Centers S C)
    (hp : a.DecoderLoss S P Q C) (hi : a.Initial c V) (hu : a.Cutoff S P Q c p) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) :=
  a.from_last S P Q c h g sep hs ha hc hp hi (a.last_claim S P Q c p g ha hc hp hu)

end Sampler

end MIPStar.GapFormal.ScalePrice
