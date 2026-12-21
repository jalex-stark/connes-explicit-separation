import Connes.GapFormal.WideRecover
import Mathlib.FieldTheory.Finite.GaloisField

/-! costfirst.tex. Padding is internal to the proof and does not enter the protocol (sec:intermediate). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Wide

section
open Grove Grove.Bill Grove.Raw HS Wire Real

variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))

/-- Coordinates to apply the Scan comparison. Only the projection onto V is measured. -/
structure Chart (F E Z : Type) where
  linear : Point E ≃ V F × Z
  ask : (Lines F × F) ↪ Line E
  send : F ↪ E

namespace Chart
variable (c : Chart F E Z)

/-- Project a padded point to its physical point. -/
def proj (x : Point E) := (c.linear x).1
/-- Encode a raw line through a specified point and the evaluation parameter. -/
def prompt (x : V F) (d : V F × F) := c.ask (through x d,d.2)
/-- Extend a raw label to the auxiliary point space. -/
def labels (a : Label F) (x : Point E) := c.send (a.val (c.proj x))

/-- Realize the raw sampling law in the padded geometry. -/
def geometry : Geometry E where
  lines x := (Dirs).map (c.prompt (c.proj x))
  batches := Draw.uniform _
  atSlot _ _ := 0
  scalar _ a := a 0
  compress _ _ _ := 0

omit [Module F Z] in
/-- Projection of a uniform padded point is uniform. -/
lemma proj_avg (f : V F → ℝ) : (All).E (fun x => f (c.proj x)) = (Pts).E f := by
  refine (uniform_equiv c.linear (fun x => f x.1)).trans ?_
  rw [uniform_prod]
  simp only [Draw.const]

omit [Module F Z] in
/-- Discard the unused components of the padded direction average. -/
lemma dir_avg (g : V F × F → ℝ) :
    (Draw.uniform ((V F × Z) × F)).E (fun d => g (d.1.1,d.2)) = (Dirs).E g := by
  simp only [uniform_prod,Draw.const]

/-- Express padded incidence by raw parameter sampling. -/
lemma incidence (g : Point E → Line E → ℝ) :
    (All).E (fun x => (c.geometry.lines x).E (g x)) =
    (Draw.uniform ((V F × Z) × (V F × Z))).E (fun w => (Par).E
      fun i => g (c.linear.symm (run w i)) (c.ask ((w.1.1,w.2.1),i))) := by
  rw [← uniform_equiv c.linear.symm]
  have k := incident (fun x w t => g (c.linear.symm x) (c.ask ((w.1.1,w.2.1),t)))
  refine Eq.trans ?_ k
  refine Draw.cong _ fun x => ?_
  simp only [geometry,Draw.map_E,proj,Equiv.apply_symm_apply]
  exact (dir_avg (Z:=Z) (fun d => g (c.linear.symm x) (c.prompt x.1 d))).symm

end Chart

end

/-! Uniform ordered pairs in the padded incidence space (sec:intermediate). -/
open Grove Grove.Bill Grove.Raw HS Wire Real Channel Leakage

variable {F E Z ι κ : Type} [Field F] [Fintype F] [Field E] [Fintype E]
  [Fintype Z] [AddCommGroup Z] [Module F Z]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
local notation "Par" => (Draw.uniform F)
local notation "All" => (Draw.uniform (Point E))

namespace Chart

variable (c : Chart F E Z)
local notation "Domain" => ((V F × Z) × (V F × Z))

section

/-- Project the auxiliary line onto its physical coordinates. -/
def base (w : Domain) : Lines F := (w.1.1,w.2.1)

/-- Supply the padded slots and their pairwise uniform sampling law. -/
def slots (q : Fintype.card F = 2^18) : Slots c.geometry Domain F where
  atPt w t := c.linear.symm (run w t)
  prompt w t := c.ask (base w,t)
  size := q
  incidence := c.incidence
  single i g := (single i (fun x => g (c.linear.symm x))).trans
    (uniform_equiv c.linear.symm g)
  pair i j k g := by
    rw [Wide.pair k (fun x y => g (c.linear.symm x) (c.linear.symm y))]
    simp only [uniform_equiv c.linear.symm]
    exact uniform_equiv c.linear.symm (fun x => (All).E (g x))

/-- Recover a raw line and parameter from the encoded prompt. -/
def query (w : Line E) := Function.invFun c.ask w
/-- Embed a raw polynomial evaluation into the auxiliary scalar alphabet. -/
def coded (w : Lines F × F) (a : Answer F) : Word E := fun _ => c.send (readAt w.2 a)

variable (Q : Lines F → Projectors (Answer F) ι)

variable [DecidableEq E]
/-- Realize physical line measurements as instruments for the auxiliary geometry. -/
def instruments : Instruments E ι where
  line w := HS.coarse (Q (c.query w).1) (c.coded (c.query w))
  batch _ := HS.coarse (Q (0,0)) (fun _ => 0)

omit [Field E] [Fintype Z] [AddCommGroup Z] [Module F Z] in
/-- At a valid prompt the two coarse grainings reduce to a single evaluation. -/
theorem asked (w : Lines F) (t : F) :
    (c.instruments Q).line (c.ask (w,t)) = HS.coarse (Q w) (c.coded (w,t)) := by
  have h : c.query (c.ask (w,t)) = (w,t) := Function.leftInverse_invFun c.ask.injective _
  simp only [instruments,h]

omit [Fintype Z] [AddCommGroup Z] [Module F Z] in
/-- Identify the observed scalar projectors with encoded evaluations. -/
theorem observed (x : Point E) (w : Lines F) (t : F) :
    (scan c.geometry (c.instruments Q)).P x (c.ask (w,t)) =
      HS.coarse (Q w) (fun a => c.send (readAt t a)) := by
  simp only [scan,asked,HS.grouped]
  rfl

end

/-! Scalar readout and exact labels for raw lines (sec:intermediate). -/
variable [DecidableEq E] (Q : Lines F → Projectors (Answer F) ι)
local notation "S₁" => (scan c.geometry (c.instruments Q))

section

/-- Verify the raw report and exact label properties of the padded measurements. -/
def review (q : Fintype.card F = 2^18) :
    Review (c.slots q) (c.instruments Q) c.labels (Answer F) where
  Q w := Q (base w)
  read _ i a := c.send (readAt i a)
  observed w i := c.observed Q _ _ _
  collision _ := by
    intro a b h
    simp only [EmbeddingLike.apply_eq_iff_eq]
    exact small_collision q a b h
  exact_read a w := by
    refine ⟨answer a (base w),fun t => ?_⟩
    simp only [reads,labels,slots,proj,Equiv.apply_symm_apply]
    rfl

/-- Evaluate physical report projectors against a density to get a classical law. -/
def measured {X : Op ι} (p : 0 ≤ X) (g : tr X = 1) (w : Lines F) :
    Draw (Answer F) where
  w i := tr ((Q w).E i*X)
  pos i := positive_pair ((Q w).pos i) p
  total := by rw [← tr_sum,← Matrix.sum_mul,(Q w).sum,Matrix.one_mul,g]

omit [Field F] [Field E] [Fintype Z] [AddCommGroup Z] [Module F Z] in
/-- Restrict a sum supported on the encoded letters to the raw alphabet. -/
theorem narrow (v : E → ℝ) (h : ∀ j, (∀ i, c.send i ≠ j) → v j = 0) :
    ∑ i : F, v (c.send i) = ∑ j, v j := by
  rw [← sum_image c.send.injective.injOn (f:=v)]
  refine sum_subset (subset_univ _) fun j _ k => h j fun i e => ?_
  exact k (mem_image.mpr ⟨i,mem_univ _,e⟩)

end

/-! costdirections.tex eq:momentgoal. Readout for a density on the raw line player. -/
section
variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)
local notation "μ" => (measured Q p g)

section

/-- Weight of a padded directional outcome against the density. -/
def weight (X : Op ι) (x : Point E) (d : V F × F) (j : E) :=
  tr (Flow.letter S₁ x (c.prompt (c.proj x) d) j*X)

omit [Fintype Z] [AddCommGroup Z] [Module F Z]
/-- The weight at an encoded scalar equals its raw conditional probability. -/
lemma report_weight (x : Point E) (d : V F × F) (i : F) :
    (nearby μ (c.proj x) d).w i = c.weight Q X x d (c.send i) := by
  unfold weight Flow.letter prompt
  rw [observed]
  simp only [nearby,localLaw,Draw.map,Signal.push,measured,HS.coarse,BridgeHybrid.group,
    BridgeHybrid.part,Matrix.sum_mul,tr_sum,c.send.injective.eq_iff]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp [tr]

/-- Unused directional outcomes have zero weight. -/
lemma report_zero (x : Point E) (d : V F × F) (j : E) (h : ∀ i, c.send i ≠ j) :
    c.weight Q X x d j = 0 := by
  unfold weight Flow.letter prompt
  rw [observed]
  simp [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,h,tr]

/-- Compute the point effect by averaging the directional weights. -/
lemma point_mean (x : Point E) (j : E) :
    tr (((S₁).M x).E j*X) = (Dirs).E (fun d => c.weight Q X x d j) := by
  rw [Scan.M,Leakage.avg]
  simp only [← m_right,mixed_trace]
  change ((Dirs).map (c.prompt (c.proj x))).E
    (fun w => tr (((S₁).P x w).E j*X)) = _
  rw [Draw.map_E]
  rfl

/-- The mean effect at an encoded value has the raw point probability. -/
lemma point_weight (x : Point E) (i : F) :
    (pointLaw μ (c.proj x)).w i = tr (((S₁).M x).E (c.send i)*X) := by
  rw [point_mean]
  exact (Dirs).cong fun d => c.report_weight Q p g x d i

/-- Unused point letters have zero weight. -/
lemma point_zero (x : Point E) (j : E) (h : ∀ i, c.send i ≠ j) :
    tr (((S₁).M x).E j*X) = 0 := by
  rw [point_mean]
  simp only [c.report_zero Q x _ j h,Draw.const]

end

/-! costdirections.tex. Restore scalar prices exactly, discarding the unused symbols (sec:directions). -/

omit [Module F Z]
/-- Recover raw collision loss in the auxiliary geometry. -/
lemma raw_eq : rawLoss μ = 1-Flow.collision S₁ X := by
  unfold rawLoss Flow.collision Flow.readings
  congr 1
  rw [← c.proj_avg (fun x => (Dirs).E (pay μ x))]
  refine (All).cong fun x => ?_
  simp only [scan,geometry,Draw.map_E]
  refine (Dirs).cong fun d => ?_
  simp only [pay,Grove.Decode.mass,report_weight c Q p g x d]
  apply c.narrow (fun j => c.weight Q X x d j ^ 2)
  intro j h
  rw [report_zero c Q x d j h]
  norm_num

/-- The raw directional change equals the spread of the padded measurement. -/
lemma change_eq : change μ = Score.spread S₁ X := by
  unfold change Score.spread Flow.sumE
  rw [← c.proj_avg (fun x => (Dirs).E (price μ x))]
  refine (All).cong fun x => ?_
  have l : (S₁).lines x = (Dirs).map (c.prompt (c.proj x)) := rfl
  rw [l,Draw.map_E]
  refine (Dirs).cong fun d => ?_
  simp only [price,Grove.Decode.dist,report_weight c Q p g x d,point_weight c Q p g x]
  apply c.narrow (fun j => (c.weight Q X x d j - tr (((S₁).M x).E j*X))^2)
  intro j h
  rw [report_zero c Q x d j h,point_zero c Q x j h]
  norm_num

/-- The padded prediction trace gives the raw agreement. -/
lemma hit_eq (a : Label F) :
    hit μ a.val = tr (prediction S₁ c.labels a*X) := by
  rw [hit,← c.proj_avg,prediction,← m_right,mixed_trace]
  exact (All).cong fun x => c.point_weight Q p g x _

/-- The padded operator price covers the raw charged loss. -/
theorem charged : tariff μ ≤ Score.debit S₁ X := by
  rw [tariff,raw_eq c Q p g,change_eq c Q p g,Score.debit]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Score.spread_le S₁ p g) (by norm_num))

end

/-! costdirections.tex and costfirst.tex. The raw score for any player. -/
variable (m : Player (scan c.geometry (c.instruments Q)) c.labels)

omit [Module F Z] in
/-- Prove the score inequality for a padded decoder using the raw recovery theorem
(sec:directions). -/
theorem scored (q : Fintype.card F = 2^18) : ScoreBound m := by
  intro X p g
  change fee ≤ Score.debit S₁ X + _
  have v := mul_pos θ_pos Score.k_pos
  rcases le_total fee (Score.debit S₁ X) with e|e
  · exact e.trans (le_add_of_nonneg_right
      (mul_nonneg v.le (positive_pair (resol_pos S₁ m.good_pos) p)))
  have k := c.charged Q p g
  obtain ⟨a,t,u,i,h,j⟩ := recover q _ (k.trans e)
  rw [c.hit_eq Q p g] at h
  exact j.trans (add_le_add ((loss_le _).trans k)
    (mul_le_mul_of_nonneg_left (Score.lower m p g a u i h) v.le))

end Chart

/-! Strip the padding from the point consistency test (sec:intermediate). -/
section
open Decoder

variable (v : ι × κ → ℂ) (M : Lines F → Projectors (Answer F) ι)
  (N : Lines F → Projectors (Answer F) κ)

section

/-- Successful raw labels with a separate failure outcome. -/
abbrev Outcome (F : Type) [Field F] := Option (Label F)

/-- Probability of a mismatch between lines through the sampled point. -/
def clash :=
  (Pts).E fun x => (Dirs).E fun d => (Dirs).E fun e =>
    event v (M (through x d)) (N (through x e))
      (fun a b => decide (readAt d.2 a ≠ readAt e.2 b))

/-- Disagreement with the inferred label, with no charge on failed decoding. -/
def predict (m : POVM (Outcome F) ι) :=
  (Pts).E fun x => (Dirs).E fun d =>
    ∑ a : Label F, ∑ b : Answer F,
      if a.val x ≠ readAt d.2 b then
        BridgeJoin.pair v (m.E (some a)) ((N (through x d)).E b) else 0

/-- Average successful-label disagreement over the two player roles. -/
def active (m : POVM (Outcome F) ι) (n : POVM (Outcome F) κ) :=
  (predict v N m + predict (reverse v) M n)/2

namespace Chart
variable (c : Chart F E Z) [DecidableEq E]
omit [Module F Z] in
/-- The padded point comparison equals the physical raw disagreement. -/
lemma actual_P :
    c.geometry.rawP (c.instruments M) (c.instruments N) v = clash v M N := by
  rw [Geometry.rawP,clash,← c.proj_avg]
  refine (All).cong fun x => ?_
  simp only [geometry,Draw.map_E,prompt,c.asked,HS.coarse,event_group,coded]
  simp only [event,decide_eq_true_eq,ne_eq,c.send.injective.eq_iff]

end Chart

end

/-! The active comparison only reads supported labels. -/
namespace Chart

variable (c : Chart F E Z) [DecidableEq E]
  (m : Player (scan c.geometry (c.instruments M)) c.labels)
  (n : Player (scan c.geometry (c.instruments N)) c.labels)
local notation "S₁" => (scan c.geometry (c.instruments M))
local notation "S₂" => (scan c.geometry (c.instruments N))

omit [Module F Z]

/-- Identify one prediction event after removing the padding (sec:intermediate). -/
lemma actual_predict : predict v N m.measurement = badPred v m S₂ := by
  rw [predict,← c.proj_avg]
  conv_lhs => arg 2; ext x; rw [Draw.sum]
  rw [Draw.sum,badPred]
  refine sum_congr rfl fun a _ => ?_
  conv_rhs => rw [missLabel,prediction,← m_const (All) (1:Op κ),← m_sub,pair_mix_r]
  refine (All).cong fun x => ?_
  change _ = BridgeJoin.pair v (m.success a) (1 - mix (c.geometry.lines x).w
    (fun w => ((S₂).P x w).E (c.labels a x)))
  conv_rhs => rw [← m_const (c.geometry.lines x) (1:Op κ),← m_sub,pair_mix_r]
  have l : c.geometry.lines x = (Dirs).map (c.prompt (c.proj x)) := rfl
  change _ = (c.geometry.lines x).E (fun i => BridgeJoin.pair v (m.success a)
    (1-((S₂).P x i).E (c.labels a x)))
  rw [l,Draw.map_E]
  refine (Dirs).cong fun d => ?_
  rw [prompt,observed,wrong_scalar]
  simp only [labels,ne_eq,c.send.injective.eq_iff]
  rfl

/-- Both physical prediction events give the mean prediction error (sec:intermediate). -/
lemma actual_active : active v M N m.measurement n.measurement = err₂ v m n := by
  unfold active err₂
  rw [actual_predict,actual_predict]

end Chart

end

/-! Existence of internal indices by cardinality (sec:intermediate). -/
section

set_option exponentiation.threshold 512
/-- Unused coordinates completing the padded point space. -/
abbrev Extra (F : Type) := Fin 171 → F

omit [Field E] in
/-- Construct the internal chart and alphabet injections by cardinality. -/
theorem chart (s : Fintype.card E = (Fintype.card F)^18) :
    Nonempty (Chart F E (Extra F)) := by
  have p : 0 < Fintype.card F := Fintype.card_pos
  have z : Fintype.card (Point E) = (Fintype.card F)^324 := by
    simp only [Point,Fintype.card_fun,Fintype.card_fin,s,← pow_mul]
  have i : Fintype.card (Point E) = Fintype.card (V F × Extra F) := by
    rw [z]
    simp only [V,Extra,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Lines F × F) ≤ Fintype.card (Line E) from by
      rw [show Fintype.card (Line E) = _ from z]
      simp only [Lines,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_add]
      rw [← pow_succ]
      exact Nat.pow_le_pow_right p (by decide))
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card F ≤ Fintype.card E from by
      rw [s]; exact Nat.le_self_pow (by decide) _)
  exact ⟨Fintype.equivOfCardEq i,a,b⟩

/-- Auxiliary fields exist without fixing a basis in the player interfaces. -/
theorem auxiliary : ∃ (K : Type) (_ : Field K) (h : Fintype K), @Fintype.card K h = 2^324 := by
  letI : Fintype (GaloisField 2 324) := Fintype.ofFinite _
  exact ⟨GaloisField 2 324,inferInstance,inferInstance,by
    rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]⟩

end

/-! costfirst.tex sec:intermediate. A raw affine-line decoder for arbitrary strategies. -/
open Decoder

variable (v : ι × κ → ℂ) (M : Lines F → Projectors (Answer F) ι)
  (N : Lines F → Projectors (Answer F) κ)

/-- The two measurements work on every vector, including a subnormalized component. -/
def Decodes :=
  ∃ (m : POVM (Outcome F) ι) (n : POVM (Outcome F) κ), ∀ v : ι × κ → ℂ,
    Enlarge.fail m n Option.isSome v ≤ 2*21^2*clash v M N ∧
    (1-4/1000)*√(active v M N m n) ≤ √(2*clash v M N) +
      4/1000*√(Enlarge.fail m n Option.isSome v)

namespace Chart
variable (c : Chart F E Z) [DecidableEq E]
include c in
/-- Construct both raw decoder measurements using a specified auxiliary chart. -/
theorem decode (q : Fintype.card F = 2^18) : Decodes M N := by
  obtain ⟨m⟩ := exists_player (scan c.geometry (c.instruments M)) c.labels
  obtain ⟨n⟩ := exists_player (scan c.geometry (c.instruments N)) c.labels
  refine ⟨m.measurement,n.measurement,fun v => ?_⟩
  have k := Raw.estimates v (c.instruments M) (c.instruments N) m n
    (c.review M q) (c.review N q) (c.scored M m q) (c.scored N n q)
  rw [c.actual_P] at k
  rw [actual_fail,c.actual_active]
  exact k
end Chart

/-- No pad cardinality, collision law, moment or operator estimate is assumed. -/
theorem decode (q : Fintype.card F = 2^18) : Decodes M N := by
  obtain ⟨K,f,r,h⟩ := auxiliary
  letI := f
  letI := r
  have k : Fintype.card K = (Fintype.card F)^18 := by
    rw [h,q,← pow_mul]
  obtain ⟨c⟩ := chart k
  exact c.decode M N q

end Wide
end MIPStar.GapFormal.ScalePrice
