import Connes.GapFormal.PrismKey
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Subfield.Basic

/-! Dinur/paper/costweighted.tex, costreuse.tex. Work inside the large
field with the fixed field of the ninth Frobenius (sec:weighted). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Hash

section
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [CharP F 2]

section

/-- Ninth iterate of the characteristic-two Frobenius. -/
def bar (F : Type) [Field F] [CharP F 2] := iterateFrobenius F 2 9
/-- Subfield fixed by the ninth Frobenius. -/
def fixed (F : Type) [Field F] [CharP F 2] := (bar F).eqLocusField (RingHom.id F)
/-- Carrier of the fixed subfield. -/
abbrev K (F : Type) [Field F] [CharP F 2] := ↥(fixed F)

/-- Conjugation fixes every element of the subfield. -/
lemma fixed_bar (a : K F) : bar F a = (a:F) := a.property

variable [Fintype F] (q : Fintype.card F = 2^18)
include q in
/-- Applying the ninth Frobenius twice gives the identity in the large field. -/
theorem involution (x : F) : bar F (bar F x) = x := by
  change (x^(2^9:ℕ))^(2^9:ℕ) = x
  rw [← pow_mul,show (2^9:ℕ)*2^9 = Fintype.card F from q.symm]
  exact FiniteField.pow_card x

/-- Trace from the quadratic extension to the fixed subfield. -/
def tr (x : F) : K F := ⟨x+bar F x,by
  change bar F _ = x+bar F x
  rw [map_add,involution q,add_comm]⟩

/-- Norm from the quadratic extension to the fixed subfield. -/
def norm (x : F) : K F := ⟨x*bar F x,by
  change bar F _ = x*bar F x
  rw [map_mul,involution q,mul_comm]⟩

/-- Trace is additive. -/
lemma add (x y : F) : tr q (x+y) = tr q x+tr q y := by
  apply Subtype.ext
  change x+y+bar F (x+y) = x+bar F x+(y+bar F y)
  rw [map_add,add_add_add_comm x y]

/-- Trace preserves differences. -/
lemma sub (x y : F) : tr q (x-y) = tr q x-tr q y := by
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add]

/-- Trace is linear over the fixed subfield. -/
lemma linear (a : K F) (x : F) : tr q (a*x) = a*tr q x := by
  apply Subtype.ext
  change (a:F)*x+bar F (a*x) = (a:F)*(x+bar F x)
  rw [map_mul,fixed_bar,mul_add]

/-- Scaling by a subfield element multiplies the norm by its square. -/
lemma scale (a : K F) (x : F) : norm q (a*x) = a^2*norm q x := by
  apply Subtype.ext
  change (a:F)*x*bar F (a*x) = (a:F)^2*(x*bar F x)
  rw [map_mul,fixed_bar]
  ring

/-- The trace vanishes exactly on the fixed elements. -/
lemma kernel (x : F) : tr q x = 0 ↔ bar F x = x := by
  rw [Subtype.ext_iff]
  change x+bar F x = 0 ↔ _
  rw [add_eq_zero_iff_neg_eq,CharTwo.neg_eq,eq_comm]

/-- Every subfield element has zero trace in characteristic two. -/
lemma vanishes (a : K F) : tr q a = 0 := (kernel q _).mpr (fixed_bar a)

/-- A nonzero element has nonzero relative norm. -/
lemma norm_ne {x : F} (h : x ≠ 0) : norm q x ≠ 0 := fun e =>
  mul_ne_zero h ((map_ne_zero_iff _ (bar F).injective).mpr h) (Subtype.ext_iff.mp e)

end

/-! Dinur/paper/costreuse.tex. A trace-one element supplies a second
basis vector over the fixed field, and nine bits index that field (sec:reuse). -/
variable [Fintype F] (q : Fintype.card F = 2^18)

section
open Polynomial

/-- Every element of the fixed field occurs as a trace. -/
theorem onto : Function.Surjective (tr q) := by
  have u : ∃ x : F, tr q x ≠ 0 := by
    by_contra! h
    have m := root_set (FiniteField.X_pow_card_sub_X_ne_zero F (p:=2^9) (by decide))
      (FiniteField.X_pow_card_sub_X_natDegree_eq F (p:=2^9) (by decide)).le
    have k (x : F) : x^(2^9:ℕ) = x := (kernel q x).mp (h x)
    simp only [eval_sub,eval_pow,eval_X,k,sub_self,filter_true,card_univ,q] at m
    exact (by decide : ¬ (2:ℕ)^18 ≤ 2^9) m
  obtain ⟨x,hx⟩ := u
  intro a
  exact ⟨↑(a/tr q x)*x,by rw [linear,div_mul_cancel₀ _ hx]⟩

/-- A trace-one element gives two coordinates over the fixed subfield. -/
def split (z : F) (hz : tr q z = 1) : K F × K F ≃ F where
  toFun p := (p.1:F) + p.2*z
  invFun x :=
    (⟨x-tr q x*z,(kernel q _).mp (by rw [sub,linear,hz,mul_one,sub_self])⟩,tr q x)
  left_inv p := by
    have m : tr q ((p.1:F) + p.2*z) = p.2 := by
      rw [add,linear,hz,vanishes,zero_add,mul_one]
    exact Prod.ext (Subtype.ext (by dsimp only; rw [m,add_sub_cancel_right])) m
  right_inv x := sub_add_cancel ..

/-- Equip the fixed subfield with its finite enumeration. -/
scoped instance fixedFinite (F : Type) [Field F] [CharP F 2] [Fintype F] : Fintype (K F) :=
  Fintype.ofFinite _

include q in
/-- The fixed subfield has exactly 512 elements. -/
theorem subcard : Fintype.card (K F) = 512 := by
  obtain ⟨z,hz⟩ := onto q 1
  have e := Fintype.card_congr (split q z hz)
  rw [Fintype.card_prod,q] at e
  nlinarith

/-- Index the subfield by the nine-bit alphabet. -/
def nine (q : Fintype.card F = 2^18) : Nine ≃ K F :=
  Fintype.equivOfCardEq (by rw [subcard q,Fintype.card_fin])

end

/-! Retain seven coordinates on the
subfield in a binary basis. Fresh uniform masks remain uniform (sec:reuse). -/
section

/-- Binary vectors of length seven. -/
abbrev Bits := Fin 7 → ZMod 2

/-- A seven-bit vector has 128 possible values. -/
lemma bits : Fintype.card Bits = 128 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

/-- Identify the binary vector alphabet with the transmitted seven-bit symbols. -/
def rename : Bits ≃ Seven :=
  Fintype.equivOfCardEq (by rw [bits,Fintype.card_fin])

include q in
/-- Choose a surjective additive map from the subfield to seven bits. -/
theorem projection : ∃ f : K F →+ Bits, Function.Surjective f := by
  letI := ZMod.algebra (K F) 2
  let b := Module.finBasis (ZMod 2) (K F)
  have m := Fintype.card_congr b.equivFun.toEquiv
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,subcard q] at m
  let n := Module.finrank (ZMod 2) (K F)
  have e : n = 9 := Nat.pow_right_injective (by decide : 2 ≤ 2) m.symm
  let i : Fin 7 ↪ Fin n := Fin.castLEEmb (by omega)
  refine ⟨⟨⟨fun x j => b.equivFun x (i j),?_⟩,?_⟩,?_⟩
  · funext j; simp
  · intro x y; funext j; simp
  · intro x
    let a : Fin n → ZMod 2 := Function.extend i x 0
    exact ⟨b.equivFun.symm a,funext fun j => by
      change b.equivFun (b.equivFun.symm a) (i j) = x j
      rw [LinearEquiv.apply_symm_apply]
      exact i.injective.extend_apply _ _ j⟩

/-- Collision probability for one distinct pair of field elements. -/
def chi : ℝ := 1/128

/-- A uniform binary vector hits a prescribed value with probability one in 128. -/
lemma coin (a : Bits) :
    (Draw.uniform Bits).E (fun x => if x = a then 1 else 0) = chi := by
  simp only [Draw.E,Draw.uniform,bits,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    if_true,Nat.cast_ofNat,chi,one_div]

/-- The additive projection carries a uniform subfield element to a uniform binary vector. -/
lemma uniform (f : K F →+ Bits) (hf : Function.Surjective f)
    (v : Bits → ℝ) :
    (Draw.uniform (K F)).E (fun x => v (f x)) = (Draw.uniform Bits).E v :=
  Lists.push f (map_add f) hf v

end

/-! Dinur/paper/costweighted.tex. Relative two-column calculation.
For proportional differences the norm term makes the second column
independent. Otherwise the two trace functionals already suffice (sec:weighted). -/

/-- Increment of the relative norm under a translation. -/
def step (x u : F) := norm q (x+u)-norm q x
/-- Trace and norm contributions to the compressed difference. -/
def column (x u : F) (w : F × K F) := tr q (w.1*u)+w.2*step q x u

/-- The norm increment separates nontrivially proportional translations. -/
lemma cross (x u : F) (c : K F) :
    step q x (c*u)-c*step q x u = (c^2-c)*norm q u := by
  apply Subtype.ext
  simp only [step,norm,Subfield.coe_sub,Subfield.coe_mul,pow_two,
    map_add,map_mul,fixed_bar]
  ring

/-- Two independent field differences allow arbitrary simultaneous trace readings. -/
lemma trace_pair {u v : F} (hu : u ≠ 0) (h : tr q (v/u) ≠ 0) (a b : K F) :
    ∃ r : F, tr q (r*u) = a ∧ tr q (r*v) = b := by
  obtain ⟨s,hs⟩ := onto q a
  let t := (b-tr q (s*(v/u)))/tr q (v/u)
  refine ⟨(s+t)/u,?_,?_⟩
  · rw [div_mul_cancel₀ _ hu,add,vanishes,hs,add_zero]
  · rw [show (s+(t:F))/u*v = (s+t)*(v/u) by ring,add_mul,add,linear]
    unfold t
    rw [div_mul_cancel₀ _ h,add_sub_cancel]

/-- A single nonzero difference allows every trace value. -/
lemma one_col {u : F} (hu : u ≠ 0) (a : K F) :
    ∃ r : F, tr q (r*u) = a := by
  obtain ⟨s,hs⟩ := onto q a
  exact ⟨s/u,by rw [div_mul_cancel₀ _ hu,hs]⟩

/-- The norm coefficient separates the two columns when the differences are proportional. -/
lemma proportional (x : F) {u : F} (hu : u ≠ 0) (c : K F) (hc : c ≠ 0)
    (hc' : c ≠ 1) (a b : K F) :
    ∃ w, column q x u w = a ∧ column q x (c*u) w = b := by
  have h : step q x (c*u)-c*step q x u ≠ 0 := by
    rw [cross,show c^2-c = c*(c-1) by ring]
    exact mul_ne_zero (mul_ne_zero hc (sub_ne_zero.mpr hc')) (norm_ne q hu)
  let t := (b-c*a)/(step q x (c*u)-c*step q x u)
  obtain ⟨r,hr⟩ := one_col q hu (a-t*step q x u)
  have k : t*(step q x (c*u)-c*step q x u) = b-c*a := div_mul_cancel₀ _ h
  refine ⟨(r,t),?_,?_⟩
  · simp only [column,hr,sub_add_cancel]
  · simp only [column,show r*((c:F)*u) = c*(r*u) by ring,linear,hr]
    linear_combination k

/-- Any two distinct nonzero translations give a surjective pair of readings. -/
theorem two_col (x : F) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (e : v ≠ u) :
    Function.Surjective (fun w => (column q x u w,column q x v w)) := by
  rintro ⟨a,b⟩
  by_cases h : tr q (v/u) = 0
  · let c : K F := ⟨v/u,(kernel q _).mp h⟩
    have hc : c ≠ 0 := fun w => div_ne_zero hv hu (Subtype.ext_iff.mp w)
    have h1 : c ≠ 1 := fun w => e ((div_eq_one_iff_eq hu).mp (Subtype.ext_iff.mp w))
    obtain ⟨w,f,g⟩ := proportional q x hu c hc h1 a b
    rw [show (c:F)*u = v from div_mul_cancel₀ _ hu] at g
    exact ⟨w,Prod.ext f g⟩
  obtain ⟨r,f,g⟩ := trace_pair q hu h a b
  exact ⟨(r,0),by simp [column,f,g]⟩

/-! Dinur/paper/costreuse.tex and costweighted.tex. Exactly one
collision at fixed norm coefficient and the two-collision moment
with a shared uniform norm coefficient (sec:reuse). -/
variable (π : K F →+ Bits) (hπ : Function.Surjective π)

section

/-- Seven-bit batch readout from a trace and a shared multiple of the norm. -/
def compress (r : F) (a : K F) (x : F) : Seven :=
  rename (π (tr q (r*x) + a*norm q x))

/-- Indicator of equal compressed values. -/
def hit (k : F → Seven) (x y : F) : ℝ := if k y = k x then 1 else 0
/-- Indicator that the additive projection kills a subfield element. -/
def indicator (t : K F) : ℝ := if π t = 0 then 1 else 0

/-- A coincidence of readouts is equivalent to a projected column being zero. -/
lemma collision (x y r : F) (a : K F) :
    hit (compress q π r a) x y = indicator π (column q x (y-x) (r,a)) := by
  have he : column q x (y-x) (r,a) =
      (tr q (r*y)+a*norm q y)-(tr q (r*x)+a*norm q x) := by
    simp only [column,step,add_sub_cancel,mul_sub,sub]
    ring
  rw [he]
  simp only [hit,compress,rename.injective.eq_iff,indicator,map_sub,sub_eq_zero]

include hπ in
/-- Translation preserves the uniform probability of a zero projection. -/
lemma average (b : K F) :
    (Draw.uniform (K F)).E (fun t => indicator π (t+b)) = chi := by
  refine (uniform_equiv (Equiv.addRight b) (indicator π)).trans ?_
  exact (uniform π hπ (fun x => if x = 0 then 1 else 0)).trans (coin _)

include hπ in
/-- A uniform subfield element projects to zero with probability one in 128. -/
lemma basic : (Draw.uniform (K F)).E (indicator π) = chi :=
  (uniform π hπ (fun x => if x = 0 then 1 else 0)).trans (coin _)

include hπ in
/-- At any fixed norm coefficient the trace draw gives the single-pair collision probability. -/
theorem one {x y : F} (h : y ≠ x) (a : K F) :
    (Draw.uniform F).E (fun r => hit (compress q π r a) x y) = chi := by
  simp_rw [collision]
  have e : Function.Surjective (fun r => tr q (r*(y-x))) :=
    fun b => one_col q (sub_ne_zero.mpr h) b
  exact (Lists.push _ (fun i j => by rw [add_mul,add]) e
    (fun t => indicator π (t+a*step q x (y-x)))).trans (average π hπ _)

/-- The difference column is additive in both key components together. -/
lemma column_add (x u : F) (b c : F × K F) :
    column q x u (b+c) = column q x u b + column q x u c := by
  simp only [column,Prod.fst_add,Prod.snd_add,add_mul,add]
  ring

include hπ in
/-- Averaging over the shared norm coefficient gives the product probability for two distinct
differences. -/
theorem two {x y z : F} (h : y ≠ x) (k : z ≠ x) (e : z ≠ y) :
    (Draw.uniform F).E (fun r => (Draw.uniform (K F)).E (fun a =>
      hit (compress q π r a) x y*hit (compress q π r a) x z)) = chi*chi := by
  have p := two_col q x (sub_ne_zero.mpr h) (sub_ne_zero.mpr k)
    (sub_left_inj.not.mpr e)
  have m := Lists.push _ (fun i j => Prod.ext (column_add q x (y-x) i j)
    (column_add q x (z-x) i j)) p (fun v => indicator π v.1*indicator π v.2)
  simp only [uniform_prod,Draw.scale,Draw.scale',basic π hπ] at m
  simp only [collision]
  exact m

end

/-! Dinur/paper/costreuse.tex eq:merged (costshort.tex). In the
comparison law two independent coefficient draws still share their
nine norm bits. The tag law is used unchanged for upper bounds. -/
section

/-- All seven-bit field readouts. -/
abbrev FunctionSet (F : Type) := F → Seven

/-- Key-indexed readout laws with fixed-key single and averaged double collision probabilities. -/
structure Masks (F : Type) [Fintype F] where
  atKey : Nine → Draw (FunctionSet F)
  fixed : ∀ a x y, y ≠ x → (atKey a).E (fun k => hit k x y) = chi
  joint : ∀ x y z, y ≠ x → z ≠ x → z ≠ y →
    (Draw.uniform Nine).E (fun a => (atKey a).E fun k => hit k x y*hit k x z) = chi*chi

namespace Masks
variable (m : Masks F)
/-- Unconditional readout with a uniform nine-bit key. -/
def random := (Draw.uniform Nine).bind m.atKey
/-- Two independent readouts conditional on the same nine-bit key. -/
def coupled := (Draw.uniform Nine).bind (fun a => (m.atKey a).product (m.atKey a))

omit [Field F] [CharP F 2] in
/-- A distinct pair collides with probability one in 128 under the unconditional draw. -/
lemma mean {x y : F} (h : y ≠ x) : m.random.E (fun k => hit k x y) = chi := by
  simp only [random,Draw.bind_E,m.fixed _ x y h,Draw.const]

omit [Field F] [CharP F 2] in
/-- Two collisions with a common first input and three distinct inputs have probability χ². -/
lemma both {x y z : F} (h : y ≠ x) (k : z ≠ x) (e : z ≠ y) :
    m.random.E (fun w => hit w x y*hit w x z) = chi*chi := by
  rw [random,Draw.bind_E,m.joint _ _ _ h k e]

/-- Exact slot marginal and weighted domination for two distinct batch positions. -/
structure Fits (b : Codes.Bundle F) : Prop where
  single : ∀ f, b.law.E (fun t => (Draw.uniform Prism.Slot).E (fun i => f (b.hash t i))) =
    m.random.E f
  joint : ∀ f, (∀ i j, 0 ≤ f i j) →
    Prism.factor*m.coupled.E (fun z => f z.1 z.2) ≤
      b.law.E (fun t => Prism.pair (b.hash t) f)

end Masks

/-- Construct the conditional readout laws from trace, norm and binary projection. -/
def masks : Masks F where
  atKey a := (Draw.uniform F).map fun r => compress q π r (nine q a)
  fixed a x y h := by rw [Draw.map_E]; exact one q π hπ h _
  joint x y z h k e := by
    simp only [Draw.map_E]
    rw [Draw.flip]
    refine Eq.trans (Draw.cong _ fun r => uniform_equiv (nine q)
      (fun a => hit (compress q π r a) x y*hit (compress q π r a) x z)) ?_
    exact two q π hπ h k e

/-- Use the 29-bit design and shared nine-bit component to build the actual batch. -/
def bundle (d : Prism.Design F) (s : Fin 12 ↪ F) : Codes.Bundle F where
  slots := s
  law := d.p.product (Draw.uniform Nine)
  rational := d.rational.product (FiniteOdds.uniform Nine)
  hash t i := compress q π (d.R t.1 i) (nine q t.2)

end

/-! The concrete 38-bit key implements
the two hash laws for the hidden slot and for a pair of distinct slots. -/

/-- The 38-bit batch key realizes both required sampling estimates (sec:reuse). -/
theorem fits (d : Prism.Design F) (s : Fin 12 ↪ F) :
    (masks q π hπ).Fits (bundle q π d s) := by
  constructor
  · intro f
    simp only [bundle,Draw.product_E,Masks.random,masks,Draw.bind_E,Draw.map_E]
    rw [Draw.flip]
    exact Draw.cong _ fun a => d.single (fun x => f (compress q π x (nine q a)))
  · intro f hf
    simp only [bundle,Draw.product_E,Masks.coupled,masks,Draw.bind_E,Draw.map_E]
    rw [d.p.flip,← Draw.scale]
    refine Draw.mono _ fun a => ?_
    let g := fun x y => f (compress q π x (nine q a)) (compress q π y (nine q a))
    exact d.dominate (f:=g) fun _ _ => hf _ _

include q in
/-- Choose a rational batch sampler and readout laws meeting the slot conditions (sec:reuse). -/
theorem exists_bundle :
    ∃ (b : Codes.Bundle F) (m : Masks F), m.Fits b := by
  obtain ⟨d⟩ := Prism.design q
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 12) ≤ Fintype.card F by rw [q,Fintype.card_fin]; decide)
  obtain ⟨f,h⟩ := projection q
  exact ⟨_,_,fits q f h d s⟩

end

/-! At a fixed point the slot index has
uniform law. At two fixed points only terms with distinct slots
are retained in the lower bound on the merged leakage (sec:reuse). -/
open Signal Wire Finset Curve
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [Fintype F]
local notation "U" => (Draw.uniform (Fin 12))
local notation "Pts" => (Draw.uniform (Point F))
local notation "Axes" => (Draw.uniform (Coord F))

variable (s : Fin 12 ↪ F)

/-- Conditional on one slot point the position index remains uniform. -/
lemma hidden (f : Fin 12 → Point F → ℝ) :
    (Axes).E (fun z => (U).E (fun i => f i (slot s z i))) =
    (Pts).E (fun x => (U).E (fun i => f i x)) := by
  rw [Draw.flip,(Pts).flip]
  exact Draw.cong _ fun i => Curve.one s i (f i)

/-- Remove coincident slot indices when using the two-point uniform law. -/
lemma distinct (f : Fin 12 → Fin 12 → Coord F → ℝ) :
    (Axes).E (fun z => (U).E (fun i => (U).E (fun j =>
      if i = j then 0 else f i j (slot s z i,slot s z j)))) =
    (Axes).E (fun z => (U).E (fun i => (U).E (fun j => if i = j then 0 else f i j z))) := by
  rw [(Axes).flip,(Axes).flip (f:=fun z i => (U).E (fun j => if i = j then 0 else f i j z))]
  refine Draw.cong _ fun i => ?_
  rw [(Axes).flip,(Axes).flip (f:=fun z j => if i = j then 0 else f i j z)]
  refine Draw.cong _ fun j => ?_
  by_cases h : i = j
  · simp only [if_pos h]
  simp only [if_neg h]
  exact Curve.two s h (f i j)

/-- An independent slot pair is distinct with probability eleven twelfths. -/
lemma slot_factor {A : Type} (k : Fin 12 → A) (f : A → A → ℝ) :
    (U).E (fun i => (U).E (fun j => if i = j then 0 else f (k i) (k j))) =
      (11/12)*Prism.pair k f := by
  simp only [Prism.pair,Prism.observe,Draw.E,Draw.uniform,Fintype.card_fin,Nat.cast_ofNat,
    ← Finset.mul_sum]
  ring

variable (b : Codes.Bundle F) (m : Masks F) (h : m.Fits b)
include h

/-- The hidden point and the single slot readout have the required joint law. -/
theorem marginal (f : Point F → FunctionSet F → ℝ) :
    (bunch F b.law).E (fun u => (U).E fun i => f (member b.slots u i) (b.hash u.2.2 i)) =
    (Pts).E (fun x => m.random.E (f x)) := by
  rw [bunch_E,Draw.flip]
  refine Eq.trans (Draw.cong _ fun k =>
    hidden b.slots (fun i z => f z (b.hash k i))) ?_
  rw [Draw.flip]
  exact Draw.cong _ fun x => h.single (f x)

/-- Distinct batch slots dominate the comparison law at the stated pair factor. -/
theorem pair_floor (f : Point F → Point F → FunctionSet F → FunctionSet F → ℝ)
    (hf : ∀ x y i j, 0 ≤ f x y i j) :
    (11/12)*Prism.factor*((Pts).E fun x => (Pts).E fun y => m.coupled.E
      fun z => f x y z.1 z.2) ≤
    (bunch F b.law).E (fun u => (U).E fun i => (U).E fun j =>
      if i = j then 0 else
        f (member b.slots u i) (member b.slots u j) (b.hash u.2.2 i) (b.hash u.2.2 j)) := by
  rw [bunch_E,(Axes).flip]
  refine le_trans ?_ (le_of_eq (Draw.cong b.law fun k => (distinct b.slots
    (fun i j z => f z.1 z.2 (b.hash k i) (b.hash k j))).symm))
  rw [b.law.flip,uniform_prod]
  simp only [slot_factor,Draw.scale,mul_assoc]
  simp only [← (Pts).scale]
  refine Draw.mono _ fun x => Draw.mono _ fun y => ?_
  exact mul_le_mul_of_nonneg_left (h.joint (f x y) (hf x y)) (by norm_num)

end MIPStar.GapFormal.ScalePrice.Hash
