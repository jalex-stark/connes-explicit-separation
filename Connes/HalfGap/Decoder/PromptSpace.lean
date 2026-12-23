import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples

/-! Dinur/paper/costpacked.tex, costreuse.tex and costscaleprice.tex.
Alphabets of a single trial. No role for the trial mixture, slot number
or unrevealed parameters is included in a prompt. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

/-- Eighteen-dimensional point over the evaluation field (sec:packed). -/
abbrev Point (F : Type) := Fin 17 → F

/-- A direction coordinate and seventeen intercepts (sec:packed). -/
abbrev Line (F : Type) := Point F

/-- Two unrestricted point vectors together with a batch key (sec:packed). -/
abbrev Batch (F : Type) := Point F × Point F × BatchKey

/-- Fifteen coefficients of a degree-at-most-fourteen line answer (sec:packed). -/
abbrev Word (F : Type) := Fin 14 → F

end MIPStar.GapFormal.Dim17.Wire
end

/-! Dinur/paper/costdecode.tex. Local scalar tasks on arbitrary
unnormalized vectors, independent of all addresses and the full test. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
namespace Wire
variable {X Y F L ι κ : Type} [Fintype F] [Nonempty F] [DecidableEq F]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype L]
open Real

/-- The data visible in P and J, independent of the old game (sec:label). -/
structure Geometry (F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  batches : Draw (Batch F)
  atSlot : Batch F → Fin 12 → Point F
  scalar : Point F → Word F → F
  compress : Batch F → Fin 12 → F → Seven

/-- The line and batch measurements of a single player (sec:label). -/
structure Instruments (F ι : Type) [Fintype F] [Fintype ι] [DecidableEq ι] where
  line : Line F → Projectors (Word F) ι
  batch : Batch F → Projectors Digest ι

namespace Geometry
variable (e : Geometry F) (A : Instruments F ι) (B : Instruments F κ)
  (s : L → Bool) (p : L → Point F → F) (M : POVM L ι) (N : POVM L κ) (u : ι × κ → ℂ)

/-- Probability mass of unequal line evaluations at a common point (sec:label). -/
def rawP := (Draw.uniform (Point F)).E fun z => (e.lines z).E fun w => (e.lines z).E fun v =>
  event u (A.line w) (B.line v) (fun a b => decide (e.scalar z a ≠ e.scalar z b))

/-- A batch entry disagrees with the compressed value of the line at its slot (sec:label). -/
def bad (b : Batch F) (i : Fin 12) (a : Word F) (d : Digest) :=
  decide (e.compress b i (e.scalar (e.atSlot b i) a) ≠ d i)

/-- Mean disagreement of the line and batch reports over both orientations (sec:label). -/
def rawJ := (e.batches.product (Draw.uniform (Fin 12))).E fun z =>
  (e.lines (e.atSlot z.1 z.2)).E fun w =>
    (event u (A.line w) (B.batch z.1) (e.bad z.1 z.2)+
     event u (A.batch z.1) (B.line w) (fun a b => e.bad z.1 z.2 b a))/2

end Geometry
end Wire
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdirections.tex sec:directions. Parametrize each
line by its first coordinate, and record its slope and 16 intercepts. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Seventeen transverse line coordinates (sec:directions). -/
abbrev Tail (F : Type) := Fin 16 → F

/-- Linear change of coordinates on the point space (sec:directions). -/
abbrev Chart (F : Type) [Field F] := Point F ≃ₗ[F] Point F

/-- Curve direction with coordinates one through the seventeenth power (sec:directions). -/
def direction (s : F) : Point F := fun i => s^i.val

/-- The first direction coordinate is one (sec:directions). -/
lemma start (s : F) : direction s 0 = 1 := by simp [direction]

/-- Subtract the slope direction to recover the seventeen intercept coordinates (sec:directions). -/
def base (s : F) : Point F →ₗ[F] Tail F where
  toFun x := fun i => x i.succ - x 0 * direction s i.succ
  map_add' x y := by funext i; simp only [Pi.add_apply,add_mul]; ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Name the line through a point at a chosen direction parameter (sec:directions). -/
def name (x : Point F) (s : F) : Line F := Fin.cons s (base s x)

/-- Evaluate the named line using its first coordinate as parameter (sec:directions). -/
def run (w : Line F) (t : F) : Point F := Fin.cons 0 (Fin.tail w) + t • direction (w 0)

/-- The first coordinate of a line point equals the parameter (sec:directions). -/
lemma param (w : Line F) (t : F) : run w t 0 = t := by
  simp [run,start]

/-- Each tail coordinate is the intercept plus its slope contribution (sec:directions). -/
lemma tail (w : Line F) (t : F) (i : Fin 16) :
    run w t i.succ = w i.succ+t*direction (w 0) i.succ := by
  simp [run,Fin.tail]

/-- Renaming a point on the line recovers the same line (sec:directions). -/
lemma point_line (w : Line F) (t : F) : name (run w t) (w 0) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [name]
  · simp [name,base,param,tail]

/-- Evaluating the named line at the original first coordinate recovers the point
(sec:directions). -/
lemma line_point (x : Point F) (s : F) : run (name x s) (x 0) = x := by
  funext i
  refine Fin.cases (param _ _) (fun j => ?_) i
  simp [tail,name,base]

/-- The line name stores the slope in the first coordinate (sec:directions). -/
lemma slope (x : Point F) (s : F) : name x s 0 = s := Fin.cons_zero ..

/-- The intercept map kills the direction vector (sec:directions). -/
lemma direction_mem (s : F) : base s (direction s) = 0 := by
  funext i
  simp [base,start]

/-- Every intercept vector occurs at the fixed slope (sec:directions). -/
lemma base_onto (s : F) : Function.Surjective (base s) := by
  intro u
  exact ⟨Fin.cons 0 u, by ext i; simp [base]⟩

/-- Uniform point and slope are equivalent to uniform line and parameter (sec:directions). -/
def coordinates (c : Chart F) : Point F × F ≃ Line F × F where
  toFun z := (name (c z.1) z.2,c z.1 0)
  invFun z := (c.symm (run z.1 z.2),z.1 0)
  left_inv z := by simp only [line_point,slope,c.symm_apply_apply]
  right_inv z := by simp only [c.apply_symm_apply,point_line,param]
variable [Fintype F]

/-- Uniform choice of a curve direction through a point in chart coordinates (sec:directions). -/
def through (c : Chart F) (x : Point F) : Draw (Line F) :=
  (Draw.uniform F).map (name (c x))

/-- Exchange sampling a point and incident line for a line and uniform line parameter
(sec:directions). -/
theorem through_E (c : Chart F) (g : Point F → Line F → ℝ) :
    (Draw.uniform (Point F)).E (fun x => (through c x).E fun w => g x w) =
    (Draw.uniform (Line F)).E fun w =>
      (Draw.uniform F).E fun t => g (c.symm (run w t)) w := by
  have h := uniform_equiv (coordinates c) (fun z => g (c.symm (run z.1 z.2)) z.1)
  simpa only [uniform_prod,coordinates,Equiv.coe_fn_mk,line_point,c.symm_apply_apply,
    through,Draw.map_E] using h

end MIPStar.GapFormal.Dim17.Curve
end

/-! Dinur/paper/costdirections.tex. A nonzero linear frequency
survives at most seventeen curve directions, including on any
injectively indexed subset. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Curve
open scoped ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
variable (f : Dual F (Point F))

/-- Coefficients of a linear frequency on the coordinate basis (sec:directions). -/
def weights : Point F := fun i => f (Pi.single i 1)

/-- Expand a linear frequency in the coordinate basis (sec:directions). -/
lemma form_at (x : Point F) : f x = ∑ i, weights f i*x i := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum,map_smul,smul_eq_mul,weights,mul_comm]

/-- A frequency on the curve is a degree-at-most-seventeen evaluation (sec:directions). -/
lemma eval_dir (s : F) : f (direction s) = evalAt (n:=16) s (weights f) := by
  rw [evaluate,form_at]
  rfl

/-- A nonzero frequency gives a nonzero coefficient polynomial (sec:directions). -/
lemma nonzero (h : f ≠ 0) : poly (n:=16) (weights f) ≠ 0 := by
  intro he
  have z (i : Fin 17) : weights f i = 0 := by
    rw [← coeff_at (n:=16) (weights f) i,he,Polynomial.coeff_zero]
  apply h
  apply LinearMap.ext
  intro x
  simp [form_at f x,z]
variable [Fintype F]

/-- At most seventeen directions annihilate a nonzero frequency (sec:directions). -/
lemma roots (h : f ≠ 0) : #{s : F | f (direction s) = 0} ≤ 16 := by
  simp only [eval_dir,evalAt]
  exact root_set (nonzero f h) (poly_degree _)
variable [CharP F 2]

/-- Walsh probe corresponding to the intercept map at one slope (sec:directions). -/
def probe (s : F) : Probe (walsh F (Tail F)) (walsh F (Point F)) :=
  linearProbe (base s) (base_onto s)

/-- A frequency visible through the intercept probe must kill the direction (sec:directions). -/
lemma hit {s : F} (h : (probe s).hits f) : f (direction s) = 0 := by
  obtain ⟨g,rfl⟩ := h
  change g (base s (direction s)) = 0
  rw [direction_mem,map_zero]

/-- Bound the incidence fraction for any injectively indexed set of slopes (sec:directions). -/
theorem incidence {Ω : Type} [Fintype Ω] {v : Ω → F} (h : Function.Injective v) :
    Probe.Incidence (fun o => probe (v o)) (17/Fintype.card Ω) := by
  intro j hj
  have sub : (univ.filter fun o => (probe (v o)).hits j).image v ⊆
      univ.filter (fun s => j (direction s) = 0) := by
    intro s hs
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _,hit _ (mem_filter.mp ho).2⟩
  have e := ((card_le_card sub).trans (roots j hj)).trans (by norm_num : 16 ≤ 17)
  rw [card_image_of_injective _ h] at e
  simpa only [Nat.cast_ofNat] using fraction (fun o => (probe (v o)).hits j) e

end MIPStar.GapFormal.Dim17.Curve
end

/-! Dinur/paper/costdirections.tex sec:directions. The variance of
the line mean conditional on the hidden point, including any change
of coordinates used for the weighted sum game. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Curve
open scoped ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
variable [Fintype F] (c : Chart F)

/-- A uniform point and random incident slope give the uniform line law (sec:directions). -/
lemma marginal : (Draw.uniform (Point F)).bind (through c) = Draw.uniform (Line F) := by
  apply Draw.ext
  intro v
  rw [Draw.bind_E,through_E c (fun _ w => v w)]
  simp only [Draw.const]

/-- Mean of a line statistic conditional on its point (sec:directions). -/
def atPoint (v : Line F → ℝ) (x : Point F) := (through c x).E v

/-- Bound the conditional variance for arbitrary distinct slope choices (sec:directions). -/
theorem weighted [CharP F 2] {Ω : Type} [Fintype Ω] [Nonempty Ω] {m : Ω → F}
    (hm : Function.Injective m) (v : Ω → Tail F → ℝ) :
    Moving.variance (Draw.uniform (Point F))
      (fun x => (Draw.uniform Ω).E (fun o => v o (base (m o) (c x)))) ≤
    (17/Fintype.card Ω)*Moving.variance (Draw.uniform (Ω × Tail F))
      (fun z => v z.1 z.2) := by
  change Moving.variance _ (fun x => (Draw.uniform Ω).E
    (fun o => v o (base (m o) (c.toEquiv x)))) ≤ _
  rw [equiv_var c.toEquiv (fun x => (Draw.uniform Ω).E (fun o => v o (base (m o) x)))]
  exact Mixing.contract (fun o => probe (m o)) v (incidence hm) (by positivity)

/-- Averaging over incident lines contracts variance by seventeen divided by the field size
(sec:directions). -/
theorem line_var [CharP F 2] (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    (17/Fintype.card F)*Moving.variance (Draw.uniform (Line F)) v := by
  let f : F ≃ F := Equiv.refl _
  have e := weighted c f.injective (fun o u => v (Fin.cons o u))
  have h := equiv_var (Fin.consEquiv (fun _ : Fin 17 => F)) v
  rw [← h]
  unfold atPoint through
  simp only [Draw.map_E]
  exact e

/-- Specialize the line variance bound to the physical field (sec:directions). -/
theorem line_bound [CharP F 2] (h : Fintype.card F = 2^18) (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    W.s₀*Moving.variance (Draw.uniform (Line F)) v := by
  have e := line_var c v
  rw [h,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num] at e
  exact e

end MIPStar.GapFormal.Dim17.Curve
end

/-! Dinur/paper/costprices.tex and costreuse.tex. Keep the unrestricted
slope, including zero. Conditional on any specified distinct slots the
two points have the uniform product law. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

/-- Origin and direction vectors of an unrestricted affine batch (sec:prices). -/
abbrev Coord (F : Type) := Point F × Point F
variable (s : Fin 12 ↪ F)

/-- Evaluate the affine pair at a designated slot parameter (sec:prices). -/
def slot (b : Coord F) (i : Fin 12) := b.1 + s i • b.2

/-- Recover the point in a visible batch at one of its twelve slots (sec:prices). -/
def member (b : Batch F) (i : Fin 12) := slot s (b.1,b.2.1) i

/-- The difference of two slots is their scalar separation times the direction (sec:prices). -/
lemma slot_sub (b : Coord F) (i j : Fin 12) :
    slot s b i-slot s b j = (s i-s j) • b.2 := by
  rw [sub_smul]
  simp only [slot,add_sub_add_left_eq_sub]

/-- Two distinct slot values determine the affine pair (sec:prices). -/
lemma slot_inj {i j : Fin 12} (h : i ≠ j) :
    Function.Injective (fun b => (slot s b i,slot s b j)) := by
  intro a b hab
  obtain ⟨u,v⟩ := Prod.mk.inj hab
  have e := congrArg₂ (· - ·) u v
  dsimp only at e
  rw [slot_sub,slot_sub] at e
  have m : a.2 = b.2 := by
    have z := congrArg (fun t : Point F => (s i-s j)⁻¹ • t) e
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr (s.injective.ne h))] using z
  unfold slot at u
  rw [m] at u
  exact Prod.ext (add_right_cancel u) m
variable [Fintype F]

/-- Any designated slot of a uniform affine pair is uniform (sec:prices). -/
theorem one (i : Fin 12) (g : Point F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i)) = (Draw.uniform (Point F)).E g := by
  rw [uniform_prod,Draw.flip]
  exact (Draw.cong _ fun y => uniform_equiv (Equiv.addRight (s i • y)) g).trans (Draw.const ..)

/-- Any two distinct slots are jointly uniform (sec:prices). -/
theorem two {i j : Fin 12} (h : i ≠ j) (g : Coord F → ℝ) :
    (Draw.uniform (Coord F)).E (fun b => g (slot s b i,slot s b j)) =
      (Draw.uniform (Coord F)).E g := by
  exact uniform_equiv (Equiv.ofBijective (fun b => (slot s b i,slot s b j))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨slot_inj s h,rfl⟩)) g

/-- Append an independent key to a uniform origin and direction (sec:prices). -/
def bunch (F : Type) [Field F] [Fintype F] (p : Draw BatchKey) : Draw (Batch F) :=
  ((Draw.uniform (Coord F)).product p).map (fun b => (b.1.1,b.1.2,b.2))

/-- Evaluate the keyed batch law by sampling the affine pair and key separately (sec:prices). -/
lemma bunch_E (p : Draw BatchKey) (f : Batch F → ℝ) :
    (bunch F p).E f = (Draw.uniform (Coord F)).E (fun b => p.E fun k => f (b.1,b.2,k)) := by
  simp only [bunch,Draw.map_E,Draw.product_E]

end MIPStar.GapFormal.Dim17.Curve
end

/-! Dinur/paper/costprices.tex. Exact variance reduction by the
number of slots using the diagonal and off-diagonal laws separately. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
variable [Fintype F] (s : Fin 12 ↪ F) (p : Draw BatchKey)

/-- Average a point statistic over the twelve batch slots (sec:prices). -/
def sampled (f : Point F → ℝ) (b : Batch F) :=
  (Draw.uniform (Fin 12)).E (fun i => f (member s b i))
variable (f : Point F → ℝ)

/-- Each keyed batch slot has the uniform point marginal (sec:prices). -/
lemma member_E (i : Fin 12) :
    (bunch F p).E (fun b => f (member s b i)) = (Draw.uniform (Point F)).E f := by
  simp only [bunch_E,member,Draw.const,one]

/-- The batch average has the same mean as a uniform point (sec:prices). -/
lemma sampled_E : (bunch F p).E (sampled s f) = (Draw.uniform (Point F)).E f := by
  unfold sampled
  rw [Draw.flip]
  simp only [member_E,Draw.const]

/-- Distinct centered slots have zero cross term and identical slots give the variance
(sec:prices). -/
lemma member_pair (i j : Fin 12) :
    (bunch F p).E (fun b => f (member s b i)*f (member s b j)) =
    ((Draw.uniform (Point F)).E f)^2 +
    if j = i then Moving.variance (Draw.uniform (Point F)) f else 0 := by
  split
  next e =>
    rw [e,Moving.variance,add_sub_cancel]
    simp only [pow_two]
    exact member_E s p (fun x => f x*f x) i
  next e =>
    simp only [bunch_E,member,Draw.const,add_zero]
    rw [two s (Ne.symm e) (fun z => f z.1*f z.2),uniform_prod]
    simp only [Draw.scale,Draw.scale',sq]

/-- Averaging twelve pairwise independent slots divides the variance by twelve (sec:prices). -/
theorem sampled_var :
    Moving.variance (bunch F p) (sampled s f) =
      (1/12)*Moving.variance (Draw.uniform (Point F)) f := by
  rw [Moving.variance,sampled_E]
  have h (b : Batch F) : (sampled s f b)^2 = (Draw.uniform (Fin 12)).E fun i =>
      (Draw.uniform (Fin 12)).E fun j => f (member s b i)*f (member s b j) :=
    score_sq _ (fun i => f (member s b i))
  simp_rw [h]
  rw [Draw.flip]
  simp_rw [(bunch F p).flip,member_pair,Draw.add,Draw.const]
  have hi (i : Fin 12) (r : ℝ) :
      (Draw.uniform (Fin 12)).E (fun j => if j = i then r else 0) = (1/12)*r := by
    simp [Draw.E,Draw.uniform]
  simp only [hi,Draw.const]
  ring

end MIPStar.GapFormal.Dim17.Curve
end

/-! Dinur/paper/costdirections.tex, an information set. Any 18
distinct directions form a basis. Prove this via the dual root count. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
variable (s : Fin 17 ↪ F)

/-- Send a coordinate vector to its linear combination of the eighteen chosen directions
(sec:directions). -/
def synthesis : Point F →ₗ[F] Point F where
  toFun z := ∑ i, z i • direction (s i)
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' x y := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

/-- The images of the coordinate basis vectors are the selected curve directions
(sec:directions). -/
lemma column (i : Fin 17) :
    synthesis s (Pi.single i 1) = direction (s i) := by
  simp [synthesis,Pi.single_apply,ite_smul]
variable [Fintype F]

/-- Eighteen distinct direction parameters give an invertible synthesis map (sec:directions). -/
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

/-- Linear coordinate chart determined by the selected directions (sec:directions). -/
def chart : Chart F := LinearEquiv.ofBijective (synthesis s) (bijective s)

/-- Varying one chart coordinate traces the associated line (sec:directions). -/
lemma patch (z : Point F) (j : Fin 17) (t : F) :
    chart s (Function.update z j t) =
      chart s (Function.update z j 0) + t • direction (s j) := by
  have e : Function.update z j t = Function.update z j 0 + t • (Pi.single j 1 : Point F) := by
    funext i
    by_cases h : i = j
    · subst i; simp
    · simp [h,Function.update_of_ne]
  rw [e,map_add,map_smul,show chart s (Pi.single j 1) = _ from column s j]

/-- A legal function has degree at most fourteen on every line in a curve direction
(sec:directions). -/
def Legal (f : Point F → F) : Prop :=
  ∀ (x : Point F) (d : F), Degree 13 (fun t => f (x+t • direction d))

end MIPStar.GapFormal.Dim17.Codes
end

/-! Dinur/paper/costdirections.tex. The recovery alphabet consists
of all legal functions and one failure symbol. Use the zero label
for the unused predictions on failure. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists

/-- Alphabet of functions satisfying every directional degree restriction (sec:directions). -/
abbrev Label (F : Type) [Field F] := {f : Point F → F // Legal f}

/-- A legal function or the distinguished failure outcome (sec:directions). -/
abbrev Outcome (F : Type) [Field F] := Option (Label F)

/-- The identically zero function is a legal label (sec:directions). -/
def zero : Label F := ⟨fun _ => 0,fun _ _ => Degree.const 13 0⟩

/-- Decode a failure to the zero function when a total readout is needed (sec:directions). -/
def decoded (l : Outcome F) : Label F := l.getD zero

/-- A legal label restricts to a degree-fourteen polynomial on a named line (sec:directions). -/
lemma line_degree (l : Label F) (w : Line F) :
    Degree 13 (fun t => l.val (run w t)) := l.property (Fin.cons 0 (Fin.tail w)) (w 0)

/-- Choose fifteen coefficients for the predicted line answer (sec:directions). -/
def answer (l : Outcome F) (w : Line F) : Word F :=
  (line_degree (decoded l) w).letters.choose

/-- The chosen coefficients evaluate to the decoded label along the entire line (sec:directions). -/
lemma predicts (l : Outcome F) (w : Line F) (t : F) :
    evalAt (n:=13) t (answer l w) = (decoded l).val (run w t) :=
  (line_degree (decoded l) w).letters.choose_spec t
variable [Fintype F] (s : Fin 17 ↪ F)

/-- Read the decoded label in chart coordinates (sec:directions). -/
def reading (l : Outcome F) (z : Point F) := (decoded l).val (chart s z)

/-- Evaluate a line word at the first chart coordinate of the point (sec:directions). -/
def scalar (z : Point F) (v : Word F) := evalAt (n:=13) (chart s z 0) v

end MIPStar.GapFormal.Dim17.Codes
end

/-! Dinur/paper/costdirections.tex and costreuse.tex. Separate the
remaining local operator assertion from all record and grid data. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal

/-- Twelve slot parameters, a key law and the seven-bit compression maps (sec:directions). -/
structure Bundle (F : Type) where
  slots : Fin 12 ↪ F
  law : Draw BatchKey
  rational : FiniteOdds law
  hash : BatchKey → Fin 12 → F → Seven

namespace Bundle
variable [Fintype F] (b : Bundle F) (s : Fin 17 ↪ F)

/-- Combine the direction chart with the keyed affine batch design (sec:directions). -/
def geometry : Geometry F where
  lines := through (chart s)
  batches := bunch F b.law
  atSlot := member b.slots
  scalar := scalar s
  compress z := b.hash z.2.2

end Bundle
end MIPStar.GapFormal.Dim17.Codes
end

/-! Dinur/paper/costreuse.tex eq:merged (costshort.tex). In the
comparison law two independent coefficient draws still share their
nine norm bits. The tag law is used unchanged for upper bounds. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Hash
open scoped ScalePrice.Hash
open Signal Wire Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [CharP F 2]
variable [Fintype F] (q : Fintype.card F = 2^18)
variable (π : K F →+ Bits) (hπ : Function.Surjective π)

/-- Key-indexed readout laws with fixed-key single and averaged double collision probabilities
(eq:merged). -/
structure Masks (F : Type) [Fintype F] where
  atKey : Nine → Draw (FunctionSet F)
  fixed : ∀ a x y, y ≠ x → (atKey a).E (fun k => hit k x y) = chi
  joint : ∀ x y z, y ≠ x → z ≠ x → z ≠ y →
    (Draw.uniform Nine).E (fun a => (atKey a).E fun k => hit k x y*hit k x z) = chi*chi

namespace Masks
variable (m : Masks F)

/-- Unconditional readout with a uniform nine-bit key (eq:merged). -/
def random := (Draw.uniform Nine).bind m.atKey

/-- Two independent readouts conditional on the same nine-bit key (eq:merged). -/
def coupled := (Draw.uniform Nine).bind (fun a => (m.atKey a).product (m.atKey a))

omit [Field F] [CharP F 2] in
/-- A distinct pair collides with probability one in 128 under the unconditional draw
(eq:merged). -/
lemma mean {x y : F} (h : y ≠ x) : m.random.E (fun k => hit k x y) = chi := by
  simp only [random,Draw.bind_E,m.fixed _ x y h,Draw.const]

omit [Field F] [CharP F 2] in
/-- Two collisions with a common first input and three distinct inputs have probability χ²
(eq:merged). -/
lemma both {x y z : F} (h : y ≠ x) (k : z ≠ x) (e : z ≠ y) :
    m.random.E (fun w => hit w x y*hit w x z) = chi*chi := by
  rw [random,Draw.bind_E,m.joint _ _ _ h k e]

/-- Exact slot marginal and weighted domination for two distinct batch positions (eq:merged). -/
structure Fits (b : Codes.Bundle F) : Prop where
  single : ∀ f, b.law.E (fun t => (Draw.uniform Prism.Slot).E (fun i => f (b.hash t i))) =
    m.random.E f
  joint : ∀ f, (∀ i j, 0 ≤ f i j) →
    Prism.factor*m.coupled.E (fun z => f z.1 z.2) ≤
      b.law.E (fun t => Prism.pair (b.hash t) f)

end Masks
end MIPStar.GapFormal.Dim17.Hash
end
