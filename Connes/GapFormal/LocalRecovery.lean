import Connes.GapFormal.WireResult

/-! Dinur/paper/costdecode.tex. Local scalar tasks on arbitrary
unnormalized vectors, independent of all addresses and the full test (sec:label). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Wire

variable {X Y F L ι κ : Type} [Fintype F] [Nonempty F] [DecidableEq F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype L]
open Real

section

/-- The data visible in P and J, independent of the old game. -/
structure Geometry (F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  batches : Draw (Batch F)
  atSlot : Batch F → Fin 12 → Point F
  scalar : Point F → Word F → F
  compress : Batch F → Fin 12 → F → Seven

/-- Forget the address and transcript data, retaining only local incidence and readout. -/
def Protocol.geometry (e : Protocol X Y F) : Geometry F :=
  ⟨e.lines,e.batches,e.atSlot,e.scalar,e.compress⟩

/-- The line and batch measurements of a single player. -/
structure Instruments (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  line : Line F → Projectors (Word F) ι
  batch : Batch F → Projectors Digest ι

namespace Geometry
variable (e : Geometry F) (A : Instruments F ι) (B : Instruments F κ)
  (s : L → Bool) (p : L → Point F → F) (M : POVM L ι) (N : POVM L κ) (u : ι × κ → ℂ)

/-- Probability mass of unequal line evaluations at a common point. -/
def rawP := (Draw.uniform (Point F)).E fun z => (e.lines z).E fun w => (e.lines z).E fun v =>
  event u (A.line w) (B.line v) (fun a b => decide (e.scalar z a ≠ e.scalar z b))

/-- A batch entry disagrees with the compressed value of the line at its slot. -/
def bad (b : Batch F) (i : Fin 12) (a : Word F) (d : Digest) :=
  decide (e.compress b i (e.scalar (e.atSlot b i) a) ≠ d i)

/-- Mean disagreement of the line and batch reports over both orientations. -/
def rawJ := (e.batches.product (Draw.uniform (Fin 12))).E fun z =>
  (e.lines (e.atSlot z.1 z.2)).E fun w =>
    (event u (A.line w) (B.batch z.1) (e.bad z.1 z.2)+
     event u (A.batch z.1) (B.line w) (fun a b => e.bad z.1 z.2 b a))/2

/-- Successful left decoder disagreement with a sampled line. -/
def predictL (z : Point F) (w : Line F) := ∑ i, ∑ j,
  if Stack.disagree s (fun _ => true) (fun l => p l z) (e.scalar z) i j then
    pair u (M.E i) ((B.line w).E j) else 0

/-- Successful right decoder disagreement with a sampled line. -/
def predictR (z : Point F) (w : Line F) := ∑ i, ∑ j,
  if Stack.disagree (fun _ => true) s (e.scalar z) (fun l => p l z) i j then
    pair u ((A.line w).E i) (N.E j) else 0

/-- Average successful decoder error against a line at a uniform point. -/
def rawL := (Draw.uniform (Point F)).E fun z => (e.lines z).E fun w =>
  (e.predictR A s p N u z w+e.predictL B s p M u z w)/2

/-- Simultaneous failure and cutoff inequalities on every vector for the same pair of POVMs. -/
structure Bound : Prop where
  loss : ∀ v, Enlarge.fail M N s v ≤ W.wp*e.rawP A B v + W.wj*e.rawJ A B v
  cutoff : ∀ v, (1-W.cutoff)*√(e.rawL A B s p M N v) ≤
    √2*W.lineCut*√(e.rawP A B v)+W.cutoff*√(Enlarge.fail M N s v)

/-- One choice of POVMs for all vectors. No measurement on the full or prefix player is an input
to this task. -/
def Decodes : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Instruments F ι) (B : Instruments F κ), ∃ M N, e.Bound A B s p M N

end Geometry

end

/-! Dinur/paper/costdecode.tex, a scalar prediction on labelled
success. Only grouping and postprocessing are used for the endpoint (sec:label). -/
namespace Geometry

variable {C D : Type} [Fintype C] [Fintype D] [DecidableEq D]
  (s : L → Bool) (p : L → F) (g : D → F) (f : C → D)
  (M : POVM L ι) (N : POVM L κ) (A : Lens C ι) (B : Lens C κ)
  (u : ι × κ → ℂ) (t : F → F)

omit [Fintype F] [Nonempty F] in
/-- Applying the same function cannot create a new disagreement. -/
lemma post {a b : F} {i j : Bool} :
    i && j && decide (t a ≠ t b) → i && j && decide (a ≠ b) := by
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact fun h => ⟨h.1,fun he => h.2 (congrArg t he)⟩

/-- Distribute a fixed Boolean guard over a sum. -/
private lemma ite_sum_zero (b : Bool) (v : C → ℝ) :
    (if b then ∑ a, v a else 0) = ∑ a, if b then v a else 0 := by
  cases b <;> simp

omit [Fintype F] [Nonempty F] in
/-- Group the right answer before bounding successful left prediction error. -/
lemma postL :
    Enlarge.wrongL (M:=M) s u B (fun l => t (p l)) (fun z => t (g (f z))) ≤
    ∑ i, ∑ j, if Stack.disagree s (fun _ => true) p g i j then
      pair u (M.E i) ((BridgeHybrid.group B.toProjectors f).E j) else 0 := by
  refine sum_le_sum fun i _ => ?_
  simp only [BridgeHybrid.group,BridgeHybrid.part,pair_sum_r,ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single (f a)]
  · rw [if_pos rfl]
    split
    · rename_i h
      exact le_of_eq (if_pos (show Stack.disagree s (fun _ => true) p g i (f a) from post t h)).symm
    · split
      · exact pair_nn _ (M.posSemidef i).nonneg (B.pos _)
      · exact le_rfl
  · intro b _ h
    simp [Ne.symm h,pair]
  · simp

omit [Fintype F] [Nonempty F] in
/-- Group the left answer before bounding successful right prediction error. -/
lemma postR :
    Enlarge.wrongR (N:=N) s u A (fun l => t (p l)) (fun z => t (g (f z))) ≤
    ∑ i, ∑ j, if Stack.disagree (fun _ => true) s g p i j then
      pair u ((BridgeHybrid.group A.toProjectors f).E i) (N.E j) else 0 := by
  rw [Enlarge.wrongR,sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [BridgeHybrid.group,BridgeHybrid.part,pair_sum_l,ite_sum_zero]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single (f a)]
  · rw [if_pos rfl]
    split
    · rename_i h
      exact le_of_eq (if_pos (show Stack.disagree (fun _ => true) s g p (f a) j from post t h)).symm
    · split
      · exact pair_nn _ (A.pos _) (N.posSemidef j).nonneg
      · exact le_rfl
  · intro b _ h
    simp [Ne.symm h,pair]
  · simp

end Geometry

/-! Dinur/paper/costprices.tex. Compare the local raw losses
of costdecode.tex to the actual verifier on any common vector (sec:prices). -/
namespace Protocol

variable [Fintype X] [Fintype Y] [Nonempty X] (e : Protocol X Y F)
variable {I J : Type} [Fintype I] [Fintype J]
  (d : Decoder.Addresses X Y L L I J Weight F)
variable {t : Tariff} {f : Fees t} {q : ℝ} {hq : 0 ≤ q}
  (S : Exposure ((e.sampler d).menu.game e.verify q hq) f.price ι κ)
  (i : Site X Y) (u : ι × κ → ℂ)

section

/-- Extract left line and batch measurements from the exposed replies. -/
def fromL : Instruments F ι where
  line w := BridgeHybrid.group (S.P (line i w)).toProjectors Prod.fst
  batch z := BridgeHybrid.group (S.P (batch i z)).toProjectors fun a => a.2.1

/-- Extract right line and batch measurements from the exposed replies. -/
def fromR : Instruments F κ where
  line w := BridgeHybrid.group (S.Q (line i w)).toProjectors Prod.fst
  batch z := BridgeHybrid.group (S.Q (batch i z)).toProjectors fun a => a.2.1

omit [Fintype L]
/-- An inconsistent point value costs at most the verifier's two-line rejection. -/
theorem point_le :
    e.geometry.rawP (e.fromL d S i) (e.fromR d S i) u ≤ (e.localTests i).pointCost S u := by
  simp only [Geometry.rawP,geometry,LocalTests.pointCost,E₂,localTests,together,
    Draw.map_E,Draw.bind_E,Draw.product_E]
  refine Draw.mono _ fun z => DrawCost.on_support _ fun w hw =>
    DrawCost.on_support _ fun v hv => ?_
  rw [fromL,fromR]
  dsimp only
  rw [event_group]
  refine BridgeHybrid.event_mono _ _ _ fun a b ha => ?_
  change (!e.verify (line i w) (line i v) a b) = true
  cases h : e.verify (line i w) (line i v) a b
  · rfl
  · exact False.elim ((of_decide_eq_true ha) (e.compare_line hw hv h))

/-- A failing slot forces rejection of the actual line and batch comparison in both orders. -/
lemma batch_pair (z : Batch F) (j : Fin 12) (w : Line F)
    (hw : (e.lines (e.atSlot z j)).w w ≠ 0) :
    event u ((e.fromL d S i).line w) ((e.fromR d S i).batch z) (e.geometry.bad z j) ≤
      rejectAt S u (line i w) (batch i z) ∧
    event u ((e.fromL d S i).batch z) ((e.fromR d S i).line w)
      (fun a b => e.geometry.bad z j b a) ≤ rejectAt S u (batch i z) (line i w) := by
  simp only [fromL,fromR,event_group,Geometry.bad,geometry]
  constructor
  · refine BridgeHybrid.event_mono _ _ _ fun a b ha => ?_
    change (!e.verify (line i w) (batch i z) a b) = true
    cases h : e.verify (line i w) (batch i z) a b
    · rfl
    · exact False.elim ((of_decide_eq_true ha) (e.compare_batch hw h))
  · refine BridgeHybrid.event_mono _ _ _ fun a b ha => ?_
    change (!e.verify (batch i z) (line i w) a b) = true
    cases h : e.verify (batch i z) (line i w) a b
    · rfl
    · exact False.elim ((of_decide_eq_true ha) (e.compare_batch hw (e.swap h)))

/-- Pay raw line and batch mismatch from the oriented J test. -/
theorem batch_le :
    e.geometry.rawJ (e.fromL d S i) (e.fromR d S i) u ≤
    E₂ (fair (e.localTests i).J) (rejectAt S u) := by
  unfold Geometry.rawJ
  simp only [E₂,fair_E,localTests,packed,Draw.map_E,Draw.bind_E]
  simp only [div_eq_mul_inv,← Draw.scale',← Draw.add]
  refine Draw.mono _ fun z => DrawCost.on_support _ fun w hw =>
    mul_le_mul_of_nonneg_right ?_ (by norm_num)
  exact (e.batch_pair d S i u z.1 z.2 w hw).elim add_le_add

end

/-! Dinur/paper/costdecode.tex eq:cutoff and costdirect.tex. Apply
one local decoder at each address. Endpoint postprocessing cannot
increase the prediction error. -/
variable (b : e.Book d) (M : Site X Y → POVM L ι) (N : Site X Y → POVM L κ)

/-- The terminal postprocessing cannot increase the raw prediction error. -/
theorem predict_le (z : Pair X Y) :
    (e.sampler d).predError S (e.claims d b) (e.pointTest d b) M N z u ≤
      e.geometry.rawL (e.fromL d S (front z)) (e.fromR d S (front z))
        (d.anchors.ok (front z)) b.reading (M (front z)) (N (front z)) u := by
  simp only [Sampler.predError,sampler,data,Draw.product_E,Draw.map_E,claims,pointTest,
    show ∀ w, e.point z w = (fun a => e.last z w.1 (e.scalar w.1 a.1)) from fun _ => rfl,
    show ∀ v, b.sums z v (Fin.last 18) = fun l => e.last z v (b.reading l v)
      from fun v => funext (b.last z v),Draw.const,Geometry.rawL]
  refine Draw.mono _ fun v => Draw.mono _ fun w => div_le_div_of_nonneg_right
    (add_le_add ?_ ?_) (by norm_num)
  · exact Geometry.postR (d.anchors.ok (front z)) (fun l => b.reading l v)
      (e.scalar v) Prod.fst (N (front z)) (S.P (line (front z) w)) u (e.last z v)
  · exact Geometry.postL (d.anchors.ok (front z)) (fun l => b.reading l v)
      (e.scalar v) Prod.fst (M (front z)) (S.Q (line (front z) w)) u (e.last z v)

/-- Use the local failure and cutoff inequalities at each address. -/
theorem use_bounds (h : ∀ i, e.geometry.Bound (e.fromL d S i) (e.fromR d S i)
    (d.anchors.ok i) b.reading (M i) (N i)) :
    (e.sampler d).Recovery S (e.claims d b) (e.pointTest d b) M N := by
  constructor
  · intro i v
    exact ((h i).loss v).trans (add_le_add
      (mul_le_mul_of_nonneg_left (e.point_le d S i v) W.mixWeights.1.le)
      (mul_le_mul_of_nonneg_left (e.batch_le d S i v) W.mixWeights.2.1.le))
  · intro z v
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (e.predict_le d S v b M N z))
      (sub_nonneg.mpr W.cutoff_range.2.le)).trans (((h (front z)).cutoff v).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt (e.point_le d S (front z) v))
          (by unfold W.lineCut; positivity)) _))

/-- Choose a fixed pair of recovery POVMs at every address. -/
theorem recovers (h : ∀ i, e.geometry.Decodes (d.anchors.ok i) b.reading) :
    (e.sampler d).Recovers (e.claims d b) (e.pointTest d b) := by
  intro ι κ _ _ _ _ t f q hq E
  choose M N he using fun i => h i ι κ (e.fromL d E i) (e.fromR d E i)
  exact ⟨M,N,e.use_bounds d E b M N he⟩

end Protocol

end Wire
end MIPStar.GapFormal.ScalePrice
