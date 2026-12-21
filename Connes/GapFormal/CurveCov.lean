import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Connes.GapFormal.LocalRecovery
import Connes.Dinur.BridgeFourier.Characters

/-! Dinur/paper/costdirections.tex and costpacked.tex. Coefficient
vectors give degree bounds and distinct reports rarely agree (sec:directions). -/
noncomputable section

namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Polynomial Finset
open scoped Polynomial
set_option maxHeartbeats 600000

variable {F : Type} [Field F] {n : ℕ}

/-- Polynomial with the prescribed finite list of coefficients. -/
def poly (v : Fin (n+1) → F) := ∑ i, C (v i)*X^i.val
/-- Evaluate a coefficient vector at a field element. -/
def evalAt (t : F) (v : Fin (n+1) → F) := (poly v).eval t

/-- Read back a listed coefficient from its polynomial. -/
lemma coeff_at (v : Fin (n+1) → F) (i : Fin (n+1)) :
    (poly v).coeff i.val = v i := by
  simp only [poly,finset_sum_coeff,coeff_C_mul_X_pow,Fin.val_inj]
  simp

/-- Expand report evaluation as a finite power sum. -/
lemma evaluate (t : F) (v : Fin (n+1) → F) :
    evalAt t v = ∑ i, v i*t^i.val := by
  simp only [evalAt,poly,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

/-- A list of length n plus one has degree at most n. -/
theorem poly_degree (v : Fin (n+1) → F) :
    (poly v).natDegree ≤ n := by
  exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

/-- Different coefficient vectors define different polynomials. -/
theorem poly_injective : Function.Injective (poly (n:=n) (F:=F)) := by
  intro u v h
  funext i
  rw [← coeff_at u i,h,coeff_at]

/-- List the coefficients through degree n. -/
def array (p : F[X]) (i : Fin (n+1)) := p.coeff i.val

/-- Rebuild a bounded-degree polynomial from its listed coefficients. -/
theorem rebuild (p : F[X]) (h : p.natDegree ≤ n) :
    poly (array (n:=n) p) = p := by
  ext k
  by_cases e : k < n+1
  · exact coeff_at (array p) ⟨k,e⟩
  · have hk : n < k := by omega
    rw [coeff_eq_zero_of_natDegree_lt ((poly_degree _).trans_lt hk),
      coeff_eq_zero_of_natDegree_lt (h.trans_lt hk)]

variable [Fintype F] [DecidableEq F]

/-- A nonzero polynomial of degree at most n has at most n roots. -/
lemma root_set {p : F[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ n) :
    #{x : F | p.eval x = 0} ≤ n := by
  have e : univ.filter (fun x => p.eval x = 0) ⊆ p.roots.toFinset := by
    intro x hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (mem_filter.mp hx).2)
  exact (card_le_card e).trans ((Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd))

/-- Distinct reports agree on at most n field elements. -/
lemma roots_diff {u v : Fin (n+1) → F} (h : u ≠ v) :
    #{x : F | evalAt x u = evalAt x v} ≤ n := by
  have e := root_set (p:=poly u-poly v) (sub_ne_zero.mpr (poly_injective.ne h))
    (natDegree_sub_le _ _ |>.trans (max_le (poly_degree _) (poly_degree _)))
  simpa only [eval_sub,sub_eq_zero,evalAt] using e

/-- Divide the root count by the field size to price uniform evaluation collisions. -/
lemma collision (k : ℕ) :
    HS.Collision (Draw.uniform F) (evalAt (n:=k)) (k/(Fintype.card F:ℝ)) := by
  intro u v h
  simp only [Draw.E,Draw.uniform,← Finset.mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast roots_diff h) (by positivity)

/-- Apply the degree-56 collision estimate to the actual full reports. -/
theorem report_collision (q : Fintype.card F = 2^18) :
    HS.Collision (Draw.uniform F) (evalAt (n:=56)) W.rootError := by
  simpa only [q,Nat.cast_pow,Nat.cast_ofNat,W.rootError,show (2:ℝ)^18 = 262144 by norm_num]
    using (collision (F:=F) 56)

end MIPStar.GapFormal.ScalePrice.Wire

/-! Dinur/paper/costdirections.tex sec:directions. Extend the argument
in BridgeFourier.Probe.contract to functions that depend on the probe.
This is needed because the slope is visible. -/
namespace MIPStar.GapFormal.ScalePrice.Mixing
open Signal Connes.Dinur BridgeFourier Finset
open scoped Classical
set_option maxHeartbeats 800000

variable {X Y I J Ω : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype Ω] [Nonempty X] [Nonempty Y] [Nonempty Ω] [Zero I] [Zero J]
  {A : Frame X I} {B : Frame Y J} (p : Ω → Probe A B)
  (f : Ω → X → ℝ)

/-- Uniform expectation agrees with the Fourier mean. -/
lemma avg (g : X → ℝ) : (Draw.uniform X).E g = mean g := by
  simp only [Draw.E,Draw.uniform,mean,Finset.mul_sum]

/-- Uniform variance agrees with the Fourier variance. -/
lemma var (g : X → ℝ) : Moving.variance (Draw.uniform X) g = BridgeFourier.variance g := by
  rw [Moving.variance,avg,avg,BridgeFourier.variance]

omit [Fintype Ω] [Nonempty Ω] in
/-- Pulling back along a probe preserves the uniform mean. -/
lemma pullback_mean (o : Ω) (g : X → ℝ) :
    (Draw.uniform Y).E (fun x => g ((p o).apply x)) = (Draw.uniform X).E g := by
  rw [avg,avg,(p o).mean_pull]

/-- Incidence of the images of the frequency maps bounds the variance of the average, retaining
the actual directional variances. -/
theorem varies {s : ℝ} (h : Probe.Incidence p s) :
    BridgeFourier.variance (fun x => mean (fun o => f o ((p o).apply x))) ≤
    s * mean (fun o => BridgeFourier.variance (f o)) := by
  let g := fun o x => f o ((p o).apply x)
  have e (j : J) : B.centered (fun x => mean (fun o => g o x)) j ≤
      s * mean (fun o => B.centered (g o) j) := by
    by_cases hj : j = 0
    · simp [hj,Frame.centered]
    simp only [Frame.centered,if_neg hj,B.coeff_average]
    exact support_bound _ _ s (fun o u => (p o).coeff_zero_of_miss (f o) j u) (h j hj)
  rw [← B.variance_eq]
  refine le_trans (sum_le_sum fun j _ => e j) (le_of_eq ?_)
  rw [← mul_sum,← mean_sum]
  have hv (o) : BridgeFourier.variance (g o) = BridgeFourier.variance (f o) := (p o).variance_pull _
  simp_rw [B.variance_eq,hv]

/-- Bound the variance of the averaged pullback by the incidence rate times the joint variance. -/
theorem contract {s : ℝ} (h : Probe.Incidence p s) (hs : 0 ≤ s) :
    Moving.variance (Draw.uniform Y)
      (fun x => (Draw.uniform Ω).E (fun o => f o ((p o).apply x))) ≤
    s * Moving.variance (Draw.uniform (Ω × X)) (fun z => f z.1 z.2) := by
  simp only [var,avg]
  refine (varies p f h).trans (mul_le_mul_of_nonneg_left ?_ hs)
  have hv := variance_pos (Draw.uniform Ω) (fun o => mean (f o))
  rw [var,BridgeFourier.variance] at hv
  rw [BridgeFourier.variance,mean_prod,mean_prod]
  have e : mean (fun o => BridgeFourier.variance (f o)) =
      mean (fun o => mean (fun x => f o x^2)) - mean (fun o => mean (f o)^2) := by
    simp only [BridgeFourier.variance,mean,Finset.sum_sub_distrib,mul_sub]
  rw [e]
  exact sub_le_sub_left (sub_nonneg.mp hv) _

end MIPStar.GapFormal.ScalePrice.Mixing

/-! Parametrize each
line by its first coordinate, and record its slope and 17 intercepts. -/
namespace MIPStar.GapFormal.ScalePrice.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F]

section

/-- Seventeen transverse line coordinates. -/
abbrev Tail (F : Type) := Fin 17 → F
/-- Linear change of coordinates on the point space. -/
abbrev Chart (F : Type) [Field F] := Point F ≃ₗ[F] Point F

/-- Curve direction with coordinates one through the seventeenth power. -/
def direction (s : F) : Point F := fun i => s^i.val

/-- The first direction coordinate is one. -/
lemma start (s : F) : direction s 0 = 1 := by simp [direction]

/-- Subtract the slope direction to recover the seventeen intercept coordinates. -/
def base (s : F) : Point F →ₗ[F] Tail F where
  toFun x := fun i => x i.succ - x 0 * direction s i.succ
  map_add' x y := by funext i; simp only [Pi.add_apply,add_mul]; ring
  map_smul' c x := by
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    ring

/-- Name the line through a point at a chosen direction parameter. -/
def name (x : Point F) (s : F) : Line F := Fin.cons s (base s x)
/-- Evaluate the named line using its first coordinate as parameter. -/
def run (w : Line F) (t : F) : Point F := Fin.cons 0 (Fin.tail w) + t • direction (w 0)

/-- The first coordinate of a line point equals the parameter. -/
lemma param (w : Line F) (t : F) : run w t 0 = t := by
  simp [run,start]

/-- Each tail coordinate is the intercept plus its slope contribution. -/
lemma tail (w : Line F) (t : F) (i : Fin 17) :
    run w t i.succ = w i.succ+t*direction (w 0) i.succ := by
  simp [run,Fin.tail]

/-- Renaming a point on the line recovers the same line. -/
lemma point_line (w : Line F) (t : F) : name (run w t) (w 0) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [name]
  · simp [name,base,param,tail]

/-- Evaluating the named line at the original first coordinate recovers the point. -/
lemma line_point (x : Point F) (s : F) : run (name x s) (x 0) = x := by
  funext i
  refine Fin.cases (param _ _) (fun j => ?_) i
  simp [tail,name,base]

/-- The line name stores the slope in the first coordinate. -/
lemma slope (x : Point F) (s : F) : name x s 0 = s := Fin.cons_zero ..

/-- The intercept map kills the direction vector. -/
lemma direction_mem (s : F) : base s (direction s) = 0 := by
  funext i
  simp [base,start]

/-- Every intercept vector occurs at the fixed slope. -/
lemma base_onto (s : F) : Function.Surjective (base s) := by
  intro u
  exact ⟨Fin.cons 0 u, by ext i; simp [base]⟩

/-- Uniform point and slope are equivalent to uniform line and parameter. -/
def coordinates (c : Chart F) : Point F × F ≃ Line F × F where
  toFun z := (name (c z.1) z.2,c z.1 0)
  invFun z := (c.symm (run z.1 z.2),z.1 0)
  left_inv z := by simp only [line_point,slope,c.symm_apply_apply]
  right_inv z := by simp only [c.apply_symm_apply,point_line,param]

variable [Fintype F]
/-- Uniform choice of a curve direction through a point in chart coordinates. -/
def through (c : Chart F) (x : Point F) : Draw (Line F) :=
  (Draw.uniform F).map (name (c x))

/-- Exchange sampling a point and incident line for a line and uniform line parameter. -/
theorem through_E (c : Chart F) (g : Point F → Line F → ℝ) :
    (Draw.uniform (Point F)).E (fun x => (through c x).E fun w => g x w) =
    (Draw.uniform (Line F)).E fun w =>
      (Draw.uniform F).E fun t => g (c.symm (run w t)) w := by
  have h := uniform_equiv (coordinates c) (fun z => g (c.symm (run z.1 z.2)) z.1)
  simpa only [uniform_prod,coordinates,Equiv.coe_fn_mk,line_point,c.symm_apply_apply,
    through,Draw.map_E] using h

end

/-! Dinur/paper/costdirections.tex. A nonzero linear frequency
survives at most seventeen curve directions, including on any
injectively indexed subset (sec:directions). -/
section
variable (f : Dual F (Point F))

/-- Coefficients of a linear frequency on the coordinate basis. -/
def weights : Point F := fun i => f (Pi.single i 1)

/-- Expand a linear frequency in the coordinate basis. -/
lemma form_at (x : Point F) : f x = ∑ i, weights f i*x i := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum,map_smul,smul_eq_mul,weights,mul_comm]

/-- A frequency on the curve is a degree-at-most-seventeen evaluation. -/
lemma eval_dir (s : F) : f (direction s) = evalAt (n:=17) s (weights f) := by
  rw [evaluate,form_at]
  rfl

/-- A nonzero frequency gives a nonzero coefficient polynomial. -/
lemma nonzero (h : f ≠ 0) : poly (n:=17) (weights f) ≠ 0 := by
  intro he
  have z (i : Fin 18) : weights f i = 0 := by
    rw [← coeff_at (n:=17) (weights f) i,he,Polynomial.coeff_zero]
  apply h
  apply LinearMap.ext
  intro x
  simp [form_at f x,z]

variable [Fintype F]

/-- At most seventeen directions annihilate a nonzero frequency. -/
lemma roots (h : f ≠ 0) : #{s : F | f (direction s) = 0} ≤ 17 := by
  simp only [eval_dir,evalAt]
  exact root_set (nonzero f h) (poly_degree _)

/-- Enumerate the dual space of a finite vector space. -/
scoped instance dualSpace (K V : Type) [Field K] [AddCommGroup V]
    [Module K V] [Fintype V] : Fintype (Dual K V) := dualEnum K V

variable [CharP F 2]
/-- Walsh probe corresponding to the intercept map at one slope. -/
def probe (s : F) : Probe (walsh F (Tail F)) (walsh F (Point F)) :=
  linearProbe (base s) (base_onto s)

/-- A frequency visible through the intercept probe must kill the direction. -/
lemma hit {s : F} (h : (probe s).hits f) : f (direction s) = 0 := by
  obtain ⟨g,rfl⟩ := h
  change g (base s (direction s)) = 0
  rw [direction_mem,map_zero]

omit [CharP F 2] [Fintype F] in
/-- Convert a support count into a uniform indicator bound. -/
lemma fraction {Ω : Type} [Fintype Ω] (p : Ω → Prop) {k : ℕ}
    (h : #{o | p o} ≤ k) : mean (fun o => bit (p o)) ≤ (k:ℝ)/Fintype.card Ω := by
  simp only [mean,bit,← sum_filter,sum_const,nsmul_eq_mul,mul_one,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

/-- Bound the incidence fraction for any injectively indexed set of slopes. -/
theorem incidence {Ω : Type} [Fintype Ω] {v : Ω → F} (h : Function.Injective v) :
    Probe.Incidence (fun o => probe (v o)) (17/Fintype.card Ω) := by
  intro j hj
  have sub : (univ.filter fun o => (probe (v o)).hits j).image v ⊆
      univ.filter (fun s => j (direction s) = 0) := by
    intro s hs
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hs
    exact mem_filter.mpr ⟨mem_univ _,hit _ (mem_filter.mp ho).2⟩
  have e := (card_le_card sub).trans (roots j hj)
  rw [card_image_of_injective _ h] at e
  simpa only [Nat.cast_ofNat] using fraction (fun o => (probe (v o)).hits j) e

end

/-! The variance of
the line mean conditional on the hidden point, including any change
of coordinates used for the weighted sum game. -/
section
variable [Fintype F] (c : Chart F)

/-- Uniform variance is invariant under a finite bijection. -/
lemma equiv_var {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (g : Y → ℝ) :
    Moving.variance (Draw.uniform X) (fun x => g (e x)) =
      Moving.variance (Draw.uniform Y) g := by
  rw [Moving.variance,Moving.variance,uniform_equiv e g,
    uniform_equiv e (fun y => g y^2)]

/-- A uniform point and random incident slope give the uniform line law. -/
lemma marginal : (Draw.uniform (Point F)).bind (through c) = Draw.uniform (Line F) := by
  apply Draw.ext
  intro v
  rw [Draw.bind_E,through_E c (fun _ w => v w)]
  simp only [Draw.const]

/-- Mean of a line statistic conditional on its point. -/
def atPoint (v : Line F → ℝ) (x : Point F) := (through c x).E v

/-- Bound the conditional variance for arbitrary distinct slope choices. -/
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

/-- Averaging over incident lines contracts variance by seventeen divided by the field size. -/
theorem line_var [CharP F 2] (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    (17/Fintype.card F)*Moving.variance (Draw.uniform (Line F)) v := by
  let f : F ≃ F := Equiv.refl _
  have e := weighted c f.injective (fun o u => v (Fin.cons o u))
  have h := equiv_var (Fin.consEquiv (fun _ : Fin 18 => F)) v
  rw [← h]
  unfold atPoint through
  simp only [Draw.map_E]
  exact e

/-- Specialize the line variance bound to the physical field. -/
theorem line_bound [CharP F 2] (h : Fintype.card F = 2^18) (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    W.s₀*Moving.variance (Draw.uniform (Line F)) v := by
  have e := line_var c v
  rw [h,show ((↑(2^18:ℕ)):ℝ) = 262144 by norm_num] at e
  exact e

end

/-! Dinur/paper/costmoving.tex and costdirections.tex. Conditional
independence given a point gives the full variance contraction in P. -/

/-- Bound twice the absolute covariance using a tunable pair of reciprocal weights (sec:moving). -/
lemma young {X : Type} [Fintype X] (p : Draw X) (f g : X → ℝ) {a : ℝ} (ha : 0 < a) :
    2*|p.E (fun i => f i*g i)-p.E f*p.E g| ≤
      a*Moving.variance p f+a⁻¹*Moving.variance p g := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_add,← mul_assoc a a⁻¹,mul_inv_cancel₀ ha.ne',one_mul]
  have h := variance_pos p (fun i => a*f i+g i)
  have k := variance_pos p (fun i => a*f i-g i)
  simp only [Moving.variance,add_sq,sub_sq,mul_pow,show ∀ x y : ℝ,
    2*(a*x)*y = (2*a)*(x*y) from fun x y => by ring,
    p.add,p.sub,p.scale] at h k
  unfold Moving.variance
  rcases le_total 0 (p.E (fun i => f i*g i)-p.E f*p.E g) with hl|hl
  · rw [abs_of_nonneg hl]
    linarith only [k]
  · rw [abs_of_nonpos hl]
    linarith only [h]

variable [Fintype F] [CharP F 2] (c : Chart F)
variable {X Y : Type} (e : Protocol X Y F)

/-- The two lines through a uniform point satisfy the required marginal and correlation laws
(sec:moving). -/
theorem P (q : Fintype.card F = 2^18) (h : e.lines = through c) :
    Moving.Coupled e.usual e.usual e.together W.s₀ := by
  constructor
  · intro f
    simp only [Protocol.together,Protocol.usual,Draw.bind_E,Draw.product_E,Draw.const]
  · intro f
    simp only [Protocol.together,Protocol.usual,Draw.bind_E,Draw.product_E,Draw.const]
  · intro f g a ha
    simp only [Protocol.together,Protocol.usual,h,Draw.bind_E,Draw.product_E,Draw.scale,
      Draw.scale']
    have k := young (Draw.uniform (Point F)) (atPoint c f) (atPoint c g) ha
    have m := marginal c
    have mf := congrArg (fun p => Draw.E p f) m
    have mg := congrArg (fun p => Draw.E p g) m
    dsimp only at mf mg
    rw [Draw.bind_E] at mf mg
    rw [m]
    unfold atPoint at k
    rw [mf,mg] at k ⊢
    refine k.trans ((add_le_add (mul_le_mul_of_nonneg_left (line_bound c q f) ha.le)
      (mul_le_mul_of_nonneg_left (line_bound c q g) (inv_pos.mpr ha).le)).trans ?_)
    exact le_of_eq (by ring)

end MIPStar.GapFormal.ScalePrice.Curve
