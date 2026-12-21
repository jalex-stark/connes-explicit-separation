import Connes.GapFormal.BatchCov
import Connes.GapFormal.Integrand

/-! Dinur/paper/costdirections.tex, an information set. Any 18
distinct directions form a basis. Prove this via the dual root count (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

section
variable (s : Fin 18 ↪ F)

/-- Send a coordinate vector to its linear combination of the eighteen chosen directions. -/
def synthesis : Point F →ₗ[F] Point F where
  toFun z := ∑ i, z i • direction (s i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' x y := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

/-- The images of the coordinate basis vectors are the selected curve directions. -/
lemma column (i : Fin 18) :
    synthesis s (Pi.single i 1) = direction (s i) := by
  simp [synthesis,Pi.single_apply,ite_smul]

variable [Fintype F]
/-- Eighteen distinct direction parameters give an invertible synthesis map. -/
theorem bijective : Function.Bijective (synthesis s) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨LinearMap.dualMap_injective_iff.mp ?_,rfl⟩
  intro f g h
  by_contra ne
  have z : univ.image s ⊆ univ.filter (fun t => (f-g) (direction t) = 0) := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply mem_filter.mpr
    rw [LinearMap.sub_apply,sub_eq_zero,← column]
    exact ⟨mem_univ _,LinearMap.congr_fun h (Pi.single i 1)⟩
  have m := (card_le_card z).trans (Curve.roots _ (sub_ne_zero.mpr ne))
  rw [card_image_of_injective _ s.injective,card_univ,Fintype.card_fin] at m
  omega

/-- Linear coordinate chart determined by the selected directions. -/
def chart : Chart F := LinearEquiv.ofBijective (synthesis s) (bijective s)

/-- Varying one chart coordinate traces the associated line. -/
lemma patch (z : Point F) (j : Fin 18) (t : F) :
    chart s (Function.update z j t) =
      chart s (Function.update z j 0) + t • direction (s j) := by
  have e : Function.update z j t = Function.update z j 0 + t • (Pi.single j 1 : Point F) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [h,Function.update_of_ne]
  rw [e,map_add,map_smul,show chart s (Pi.single j 1) = _ from column s j]

/-- A legal function has degree at most fourteen on every line in a curve direction. -/
def Legal (f : Point F → F) : Prop :=
  ∀ (x : Point F) (d : F), Degree 14 (fun t => f (x+t • direction d))

/-- Legal functions have individual degree at most fourteen in the chart. -/
theorem coordinates {f : Point F → F} (h : Legal f) :
    Individual 14 (fun z => f (chart s z)) := by
  intro j z
  have b := h (chart s (Function.update z j 0)) (s j)
  convert b using 1
  funext t
  exact congrArg f (patch s z j t)

end

/-! Dinur/paper/costdirections.tex. The recovery alphabet consists
of all legal functions and one failure symbol. Use the zero label
for the unused predictions on failure (sec:directions). -/
section
open Lists

/-- Alphabet of functions satisfying every directional degree restriction. -/
abbrev Label (F : Type) [Field F] := {f : Point F → F // Legal f}
/-- A legal function or the distinguished failure outcome. -/
abbrev Outcome (F : Type) [Field F] := Option (Label F)
/-- The identically zero function is a legal label. -/
def zero : Label F := ⟨fun _ => 0,fun _ _ => Degree.const 14 0⟩

/-- Decode a failure to the zero function when a total readout is needed. -/
def decoded (l : Outcome F) : Label F := l.getD zero
/-- Success means the outcome contains a legal function. -/
def ok (l : Outcome F) := l.isSome

/-- A legal label restricts to a degree-fourteen polynomial on a named line. -/
lemma line_degree (l : Label F) (w : Line F) :
    Degree 14 (fun t => l.val (run w t)) := l.property (Fin.cons 0 (Fin.tail w)) (w 0)

/-- Choose fifteen coefficients for the predicted line answer. -/
def answer (l : Outcome F) (w : Line F) : Word F :=
  (line_degree (decoded l) w).letters.choose

/-- The chosen coefficients evaluate to the decoded label along the entire line. -/
lemma predicts (l : Outcome F) (w : Line F) (t : F) :
    evalAt (n:=14) t (answer l w) = (decoded l).val (run w t) :=
  (line_degree (decoded l) w).letters.choose_spec t

variable [Fintype F] (s : Fin 18 ↪ F)
/-- Read the decoded label in chart coordinates. -/
def reading (l : Outcome F) (z : Point F) := (decoded l).val (chart s z)

/-- Evaluate a line word at the first chart coordinate of the point. -/
def scalar (z : Point F) (v : Word F) := evalAt (n:=14) (chart s z 0) v

/-- An incident predicted line returns exactly the chart-coordinate reading. -/
theorem accurate (l : Outcome F) (z : Point F) (w : Line F)
    (h : (through (chart s) z).w w ≠ 0) :
    scalar s z (answer l w) = reading s l z := by
  obtain ⟨t,_,rfl⟩ := Wire.preimage h
  rw [scalar,predicts,line_point]
  rfl

/-- Every decoded reading has individual degree at most fourteen. -/
theorem bound (l : Outcome F) : Individual 14 (reading s l) :=
  coordinates s (decoded l).property

variable (E : Fin 15 ↪ F) (p : Cell ↪ Grid)

/-- Extract the stored record from the selected information-set positions. -/
def record (l : Outcome F) : Record F := SumTest.restrict E p (reading s l)

/-- Any record extends to a label. No bound on degree beyond legality is imposed on the recovered
function. -/
def Capacity : Prop := ∀ v : Record F, ∃ l : Label F, record s E p (some l) = v

end

/-! Dinur/paper/costpacked.tex. The inputs needed from the first
power and its record construction. Both discrepancies use the complete
records, even if an address has probability zero (sec:packed). -/
section
open Lists Signal Connes.Dinur.BridgeJoin

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]

/-- The seven discrepancy rows of the independent-address game. -/
structure Source (X Y I J F : Type) [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Field F] [Fintype F] [DecidableEq F] where
  G : Game X Y I J
  α : Draw X
  β : Draw Y
  oddsX : FiniteOdds α
  oddsY : FiniteOdds β
  nz : G.total ≠ 0
  gap : G.qValue ≤ 1-975/1000
  free : ∀ x y, G.μ x y = α.w x*β.w y
  readX : X → Record F → I
  readY : Y → Record F → J
  A : X → Y → Record F → Rows F
  B : X → Y → Record F → Rows F
  ca : ∀ x y i, Cubic (fun v => A x y v i)
  cb : ∀ x y i, Cubic (fun v => B x y v i)
  loss : ∀ x y u v, reject G x y (readX x u) (readY y v) → A x y u ≠ B x y v
  perfect : Mirrors (fun x y u v => decide (A x y u = B x y v))

namespace Source
variable (g : Source X Y I J F) (s : Fin 18 ↪ F) (E : Fin 15 ↪ F) (p : Cell ↪ Grid)
    (m : Weight → Rows F →ₗ[F] F)
    (hm : HS.Collision (Draw.uniform Weight) (fun i v => m i v) (2/262144))

/-- Use both address laws and a linear discrepancy weight to form reversible anchors. -/
def addresses : Decoder.Addresses X Y (Outcome F) (Outcome F) I J Weight F where
  G := g.G
  α := g.α
  β := g.β
  p := Draw.uniform Weight
  nonzero := g.nz
  gap := g.gap
  free := g.free
  readX x a := g.readX x (record s E p a)
  readY y b := g.readY y (record s E p b)
  f x y k a := m k (g.A x y (record s E p a))
  g x y k b := m k (g.B x y (record s E p b))
  s := ok
  t := ok
  detect x y _ _ h _ _ := hm _ _ (g.loss x y _ _ h)

/-- The address and weight sampler has rational probabilities. -/
theorem rational :
    FiniteOdds (g.addresses s E p m hm).anchors.sample :=
  (g.addresses s E p m hm).rational g.oddsX g.oddsY (FiniteOdds.uniform _)

/-- Lift the source mirrors to correct label predictions on the chosen information set. -/
theorem complete (cp : Capacity s E p) : ∃ (Z D : Type) (_ : Fintype D) (S : Synchronous Z D)
    (q : Site X Y → Z) (l : Site X Y → D → Outcome F),
    Protocol.Accurate (g.addresses s E p m hm) S q l := by
  obtain ⟨Z,D,hD,S,u,v,a,b,h⟩ := g.perfect
  choose code encode using cp
  refine ⟨Z,D,hD,S,Sum.elim u v,Sum.elim (fun x i => some (code (a x i)))
    (fun y j => some (code (b y j))),?_⟩
  intro x y i j hij k
  have e := of_decide_eq_true (h x y i j hij)
  simp only [addresses,Sum.elim_inl,Sum.elim_inr,encode,e]

end Source

end

/-! Dinur/paper/costdirections.tex and costreuse.tex. Separate the
remaining local operator assertion from all record and grid data (sec:directions). -/
open Lists Signal

/-- Twelve slot parameters, a key law and the seven-bit compression maps. -/
structure Bundle (F : Type) where
  slots : Fin 12 ↪ F
  law : Draw BatchKey
  rational : FiniteOdds law
  hash : BatchKey → Fin 12 → F → Seven

namespace Bundle
variable [Fintype F] (b : Bundle F) (s : Fin 18 ↪ F)

/-- Combine the direction chart with the keyed affine batch design. -/
def geometry : Geometry F where
  lines := through (chart s)
  batches := bunch F b.law
  atSlot := member b.slots
  scalar := scalar s
  compress z := b.hash z.2.2

/-- Conditional line sampling has rational probabilities. -/
theorem rationalLines (z : Point F) : FiniteOdds ((b.geometry s).lines z) :=
  (FiniteOdds.uniform F).map _

/-- The batch draw has rational probabilities. -/
theorem rationalBatch : FiniteOdds (b.geometry s).batches :=
  ((FiniteOdds.uniform _).product b.rational).map _

/-- Recovery requirement for legal labels at all local instruments. -/
def Recovers [DecidableEq F] : Prop := (b.geometry s).Decodes ok (reading s)

end Bundle

end MIPStar.GapFormal.ScalePrice.Codes
