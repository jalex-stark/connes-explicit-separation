import Connes.HalfGap.Base
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.Shorten
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Survey
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Slope775

/-! Contraction by the incidence fraction 16/q, then by the twelve slots. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Curve
open Signal Wire Connes.Dinur BridgeFourier Finset Module
open ScalePrice.Wire (evalAt evaluate poly coeff_at poly_degree root_set uniform_prod uniform_equiv)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open ScalePrice.Curve (young)

section
variable [Fintype F] (c : Chart F)

/-- Uniform variance is invariant under a finite bijection (sec:directions). -/
lemma equiv_var {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (e : X ≃ Y) (g : Y → ℝ) :
    Moving.variance (Draw.uniform X) (fun x => g (e x)) =
      Moving.variance (Draw.uniform Y) g := by
  rw [Moving.variance,Moving.variance,uniform_equiv e g,
    uniform_equiv e (fun y => g y^2)]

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
    (16/Fintype.card Ω)*Moving.variance (Draw.uniform (Ω × Tail F))
      (fun z => v z.1 z.2) := by
  change Moving.variance _ (fun x => (Draw.uniform Ω).E
    (fun o => v o (base (m o) (c.toEquiv x)))) ≤ _
  rw [equiv_var c.toEquiv (fun x => (Draw.uniform Ω).E (fun o => v o (base (m o) x)))]
  exact ScalePrice.Mixing.contract (fun o => probe (m o)) v (incidence hm) (by positivity)

/-- Averaging over incident lines contracts variance by sixteen divided by the field size
(sec:directions). -/
theorem line_var [CharP F 2] (v : Line F → ℝ) :
    Moving.variance (Draw.uniform (Point F)) (atPoint c v) ≤
    (16/Fintype.card F)*Moving.variance (Draw.uniform (Line F)) v := by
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
end

section
variable [Fintype F] [CharP F 2] (c : Chart F)
variable {X : Type} [Fintype X] (e : Protocol X F)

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
end

section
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

/-- Write a squared mean as a mean over two independent samples (sec:prices). -/
lemma score_sq {I : Type} [Fintype I] (w : Draw I) (g : I → ℝ) :
    (w.E g)^2 = w.E fun i => w.E fun j => g i*g j := by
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
variable (c : Chart F) {X : Type} [Fintype X] (e : Protocol X F)

/-- Sampling a slot and incident line gives the uniform line marginal (sec:prices). -/
lemma avg_line (f : Line F → ℝ) :
    (bunch F p).E (sampled s (atPoint c f)) = (Draw.uniform (Line F)).E f := by
  rw [sampled_E]
  have m := congrArg (fun w => Draw.E w f) (marginal c)
  dsimp only at m
  rw [Draw.bind_E] at m
  exact m

/-- Combine the slot variance reduction with contraction by the incident line law (sec:prices). -/
lemma var_line [CharP F 2] (q : Fintype.card F = 2^18) (f : Line F → ℝ) :
    Moving.variance (bunch F p) (sampled s (atPoint c f)) ≤
    W.sj^2*Moving.variance (Draw.uniform (Line F)) f := by
  rw [sampled_var,W.sj,Real.sq_sqrt (by norm_num [W.s₀])]
  linarith only [line_bound c q f]

/-- Rebalance reciprocal variance weights across a square-root contraction (sec:prices). -/
lemma transfer {u v a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    a/r*(r^2*u)+(a/r)⁻¹*v = r*(a*u+a⁻¹*v) := by
  field_simp

/-- The line and batch test has its prescribed marginals and mixed correlation bound
(sec:prices). -/
theorem J [CharP F 2] (q : Fintype.card F = 2^18) (h : e.lines = through c)
    (hb : e.batches = bunch F p) (hs : e.atSlot = member s) :
    Moving.Coupled e.usual e.batches e.packed W.sj := by
  rw [Protocol.usual,h,marginal,Protocol.packed,h,hb,hs]
  constructor
  · intro f
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E]
    exact avg_line s p c f
  · intro g
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E,Draw.const]
  · intro f g a ha
    simp only [Draw.bind_E,Draw.product_E,Draw.map_E,Draw.scale']
    have hp := div_pos ha W.sj_pos
    have k := young (bunch F p) (sampled s (atPoint c f)) g hp
    rw [avg_line] at k
    refine k.trans ?_
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (var_line s p c q f) hp.le) _).trans
      (le_of_eq (transfer ha W.sj_pos))
end
variable [Fintype F] [CharP F 2] (s : Fin 12 ↪ F) (p : Draw BatchKey)
  (c : Chart F) {X : Type} [Fintype X] (e : Protocol X F)

theorem pool (q : Fintype.card F = 2^18) (h : e.lines = through c)
    (hb : e.batches = bunch F p) (hs : e.atSlot = member s) (i : X) :
    Pool.Valid (e.localTests i) :=
  ⟨ScalePrice.Wire.transported (P c e q h) (line i) (line i),
   ScalePrice.Wire.transported (J s p c e q h hb hs) (line i) (batch i)⟩

end MIPStar.GapFormal.HalfGap.Curve
end

/-! A common center from the scalar quadratic family in Gale. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Real Finset Connes.Dinur
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {t k c p q j : ℝ}

/-- The exterior charge omits the sector off both images. -/
def Scalar (t k c : ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → ∀ u v : ℝ, ∃ C : ℝ,
    2*t*(u-p*C)*(v-q*C)+(p+q-2*p*q)*C^2 ≤
      k*((1-q)/p*u^2+(1-p)/q*v^2) ∧
    (C-(u+v)/2)^2 ≤ c*((u^2/p+v^2/q)/2-((u+v)/2)^2)

/-- One nonnegative multiplier for the displacement disk. -/
def Pencil (t k c : ℝ) : Prop :=
  ∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → ∀ u v l : ℝ, 0 ≤ l →
    ∃ C : ℝ, 0 ≤ k*((1-q)/p*u^2+(1-p)/q*v^2)-
      (2*t*(u-p*C)*(v-q*C)+(p+q-2*p*q)*C^2)+
      4*l*(c*((u^2/p+v^2/q)/2-((u+v)/2)^2)-(C-(u+v)/2)^2)

private lemma radius (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (u v : ℝ) : 0 ≤ (u^2/p+v^2/q)/2-((u+v)/2)^2 := by
  have h (x a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : x^2 ≤ x^2/a :=
    (le_div_iff₀ ha).mpr (mul_le_of_le_one_right (sq_nonneg _) ha')
  linarith only [h u p hp hp',h v q hq hq',sq_nonneg (u-v)]

/-- An optimizer for each multiplier suffices, including the zero-radius case. -/
theorem Pencil.scalar (h : Pencil t k c) (ht : 1 ≤ t) (hc : 0 ≤ c) : Scalar t k c := by
  intro p q hp hp' hq hq' u v
  let m := (u+v)/2
  let A := p+q+2*(t-1)*p*q
  let B := t*(q*u+p*v)
  let e := k*((1-q)/p*u^2+(1-p)/q*v^2)
  let d := e-2*t*u*v+2*B*m-A*m^2
  let D := c*((u^2/p+v^2/q)/2-m^2)
  have ha : 0 < A := by have := sub_nonneg.mpr ht; unfold A; positivity
  have hn : 0 ≤ D := mul_nonneg hc (radius hp hp' hq hq' u v)
  have hh (j : ℝ) (hj : 0 ≤ j) : 0 ≤ (A+j)*(d+j*D)+(B-A*m)^2 := by
    obtain ⟨C,uC⟩ := h p q hp hp' hq hq' u v (j/4) (by positivity)
    have h₁ : 0 ≤ d+j*D+2*(B-A*m)*(C-m)-(A+j)*(C-m)^2 := by
      dsimp only [d,D,A,B,e,m]
      linarith only [uC]
    linarith only [sq_nonneg ((A+j)*(C-m)-(B-A*m)),
      mul_nonneg (add_nonneg ha.le hj) h₁]
  obtain ⟨w,h₁,h₂⟩ := Moving.interval ha hn hh
  refine ⟨m+w,?_,?_⟩
  · change _ ≤ e
    unfold d B A at h₂
    linarith only [h₂]
  · change (m+w-m)^2 ≤ D
    rwa [add_sub_cancel_left]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! The Gale determinant gives simultaneous feasibility for two positive eigenvalues. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Real Finset Connes.Dinur
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {t k c p q j : ℝ}

/-- Minus the scaled determinant in the two exterior coordinates. -/
def det (t k c a b l : ℝ) :=
  let X := 1+a
  let Y := 1+b
  let A := k*X*b+l*Y*(c-1+2*c*a)
  let B := k*Y*a+l*X*(c-1+2*c*b)
  let C := t+(c+1)*l
  let f := t+2*l*Y
  let g := t+2*l*X
  let D := 2*t+a+b+4*l*X*Y
  D*A*B-D*C^2*X*Y+Y*A*g^2+X*B*f^2+2*C*f*g*X*Y

def Good (t k c : ℝ) := ∀ a b l : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ l → 0 ≤ det t k c a b l

lemma clear {D A B C X Y f g : ℝ} (hx : 0 < X) (hy : 0 < Y)
    (h : 0 ≤ D*A*B-D*C^2*X*Y+Y*A*g^2+X*B*f^2+2*C*f*g*X*Y) :
    0 ≤ D/(X*Y)*(A/Y*(B/X)-(-C)^2)+A/Y*(g/X)^2+B/X*(f/Y)^2-
      2*(-C)*(f/Y)*(g/X) := by
  field_simp
  linarith only [h]

private lemma direction {a b l X Y : ℝ} (ht : 0 < t) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ l) (hx : 0 < X) (hy : 0 < Y) :
    0 < (k*X*b+l*Y*(c-1+2*c*a))/Y-2*(-(t+(c+1)*l))+
      (k*Y*a+l*X*(c-1+2*c*b))/X := by
  have f (a b x y : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) (g : 0 < x) (h : 0 < y) :
      -l ≤ (k*x*b+l*y*(c-1+2*c*a))/y := by
    rw [le_div_iff₀ h]
    linarith only [show 0 ≤ k*x*b by positivity,show 0 ≤ l*y*c by positivity,
      show 0 ≤ l*y*c*a by positivity]
  linarith only [ht,f a b X Y ha hb hx hy,f b a Y X hb ha hy hx,
    show 0 ≤ l*c by positivity]

private lemma coordinates (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ a : ℝ, 0 ≤ a ∧ p = 1/(1+a) := by
  refine ⟨1/p-1,sub_nonneg.mpr ((le_div_iff₀ hp).mpr (by simpa using hp')),?_⟩
  rw [add_sub_cancel,one_div,one_div,inv_inv]

theorem Good.pencil (h : Good t k c) (ht : 0 < t) (hk : 0 ≤ k) (hc : 0 ≤ c) :
    Pencil t k c := by
  intro p q hp hp' hq hq' u v l hl
  obtain ⟨a,ha,rfl⟩ := coordinates hp hp'
  obtain ⟨b,hb,rfl⟩ := coordinates hq hq'
  have hx : 0 < 1+a := by positivity
  have hy : 0 < 1+b := by positivity
  have f := clear hx hy (h a b l ha hb hl)
  obtain ⟨z,hz⟩ := Gale.pencil (by positivity)
    (direction ht hk hc ha hb hl hx hy) f u v
  refine ⟨z,hz.trans_eq ?_⟩
  field_simp
  ring
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Signs of the two discriminants, including the near double root on row zero. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Real Finset Connes.Dinur
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {t k c p q j : ℝ}

def Ray (a b c : ℝ) := ∀ x : ℝ, 0 ≤ x → 0 ≤ a+b*x+c*x^2

theorem ray (a b c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 ≤ b ∨ b^2 ≤ 4*a*c) :
    Ray a b c := by
  intro x hx
  simpa only [Moving.cubic,zero_mul,add_zero] using
    Moving.cubic_nn a b c 0 x hx ⟨ha,hc,le_rfl,h⟩

/-- Nonnegativity at both possible extremes of the product for a fixed sum. -/
lemma mixed {p q r s : ℝ} (h : Ray p q r) (g : Ray p q ((s+2*r)/4))
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ p+q*(x+y)+r*(x^2+y^2)+s*x*y := by
  rcases le_total (2*r) s with hu|hu
  · linarith only [h (x+y) (add_nonneg hx hy),
      mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hx hy)]
  · linarith only [g (x+y) (add_nonneg hx hy),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (x-y))]

lemma positive6 (a b c d e f g x : ℝ) (hx : 0 ≤ x)
    (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧ 0 ≤ g ∧ c^2 ≤ 4*b*d) :
    0 ≤ a+b*x+c*x^2+d*x^3+e*x^4+f*x^5+g*x^6 := by
  obtain ⟨ha,hb,hd,he,hf,hg,hh⟩ := h
  have r := ray b c d hb hd (Or.inr hh) x hx
  linarith only [mul_nonneg hx r,ha,show 0 ≤ e*x^4+f*x^5+g*x^6 by positivity]

lemma quartic (a b c d e x z : ℝ) (hx : z ≤ x)
    (h : 0 < a ∧ 0 ≤ d ∧ 0 ≤ e ∧ b^2 ≤ 4*a*(c+d*z)) :
    0 ≤ a+b*x+c*x^2+d*x^3+e*x^4 := by
  obtain ⟨ha,hd,he,hb⟩ := h
  have r := Moving.quadratic ha hb 1 x
  linarith only [r,mul_nonneg (mul_nonneg hd (sub_nonneg.mpr hx)) (sq_nonneg x),
    mul_nonneg he (show 0 ≤ x^4 by positivity)]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Separate the pure directions and the mixed contributions to the determinant. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Real Finset Connes.Dinur
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
variable {t k c p q j : ℝ}

lemma both {x y a b c d e f g i j : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (p : Ray a b c) (q : Ray d e f)
    (r : Ray d e ((g+2*f)/4)) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    0 ≤ x*(a+b*x+c*x^2)+y*(a+b*y+c*y^2)+
      x*y*(d+e*(x+y)+f*(x^2+y^2)+g*x*y+i*(x*y^2+y*x^2)+j*x^2*y^2) := by
  have h := mixed q r hx hy
  have t := (show 0 ≤ i*(x*y^2+y*x^2) by positivity)
  have u := (show 0 ≤ j*x^2*y^2 by positivity)
  exact add_nonneg (add_nonneg (mul_nonneg hx (p x hx)) (mul_nonneg hy (p y hy)))
    (mul_nonneg (mul_nonneg hx hy) (add_nonneg (add_nonneg h t) u))

lemma below (a b c d x r : ℝ) (hx : 0 ≤ x) (hy : x ≤ r)
    (h : b ≤ 0 ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ a+b*r) :
    0 ≤ Moving.cubic a b c d x := by
  obtain ⟨hb,hc,hd,h⟩ := h
  unfold Moving.cubic
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr hy),
    show 0 ≤ c*x^2+d*x^3 by positivity]

end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Choose a single moving center for the reduced cost, one coordinate at a time. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {t k c : ℝ} {ι : Type} [Fintype ι]

/-- Expected exterior cost on exactly one image. -/
def alt (C S T : ι → ℂ) := BridgeWalsh.ip C S+BridgeWalsh.ip C T-2*BridgeWalsh.ip S T

/-- Dual vectors have images u and v under the regularized mean projections (eq:ext). -/
def Feasible (P Q : Op ι) (t k c : ℝ) (u v a b C : ι → ℂ) : Prop :=
  2*t*BridgeWalsh.ip (u-P *ᵥ C) (v-Q *ᵥ C) + alt C (P *ᵥ C) (Q *ᵥ C) ≤
      k*(BridgeWalsh.ip u (a-Q *ᵥ a) + BridgeWalsh.ip v (b-P *ᵥ b)) ∧
    N₂ (C-(1/2:ℝ) • (u+v)) ≤
      c*((BridgeWalsh.ip u a + BridgeWalsh.ip v b)/2 - N₂ ((1/2:ℝ) • (u+v)))

/-- Choose a common complex center by applying the scalar inequalities in every real coordinate
(eq:ext). -/
lemma Scalar.arrays (h : Scalar t k c)
    (p q : ι → ℝ) (hp : ∀ i, p i ∈ Set.Ioc (0:ℝ) 1)
    (hq : ∀ i, q i ∈ Set.Ioc (0:ℝ) 1) (a b : ι → ℂ) :
    let u := byCoord p a
    let v := byCoord q b
    ∃ C : ι → ℂ,
      2*t*BridgeWalsh.ip (u-byCoord p C) (v-byCoord q C) +
        alt C (byCoord p C) (byCoord q C) ≤
        k*(BridgeWalsh.ip u (a-byCoord q a) + BridgeWalsh.ip v (b-byCoord p b)) ∧
      N₂ (C-(1/2:ℝ) • (u+v)) ≤
        c*((BridgeWalsh.ip u a + BridgeWalsh.ip v b)/2 - N₂ ((1/2:ℝ) • (u+v))) := by
  have hr (i : ι) (x y : ℝ) : ∃ C : ℝ,
      2*t*(p i*x-p i*C)*(q i*y-q i*C)+(p i+q i-2*p i*q i)*C^2 ≤
        k*(p i*x*(x-q i*x)+q i*y*(y-p i*y)) ∧
      (C-(1/2)*(p i*x+q i*y))^2 ≤
        c*((p i*x*x+q i*y*y)/2-((1/2)*(p i*x+q i*y))^2) := by
    obtain ⟨C,h₁,h₂⟩ := h (p i) (q i) (hp i).1 (hp i).2 (hq i).1 (hq i).2
      (p i*x) (q i*y)
    have ha := (hp i).1
    have hb := (hq i).1
    have e (r w : ℝ) (hw : 0 < w) (a : ℝ) : r/w*(w*a)^2 = r*w*a^2 := by field_simp
    have f (w : ℝ) (hw : 0 < w) (a : ℝ) : (w*a)^2/w = w*a^2 := by field_simp
    rw [e _ _ ha,e _ _ hb] at h₁
    rw [f _ ha,f _ hb] at h₂
    exact ⟨C,by linarith only [h₁],by linarith only [h₂]⟩
  choose R r₁ r₂ using fun i => hr i (a i).re (b i).re
  choose I i₁ i₂ using fun i => hr i (a i).im (b i).im
  refine ⟨fun i => ⟨R i,I i⟩,?_,?_⟩
  · simp only [alt,real_pair,Pi.sub_apply,Complex.sub_re,Complex.sub_im,
      (coord_apply ..).1,(coord_apply ..).2,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [r₁ i,i₁ i]
  · simp only [sq_coords,real_pair,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
      Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,(coord_apply ..).1,(coord_apply ..).2,Finset.mul_sum,
      ← sum_add_distrib,Finset.sum_div,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    linarith only [r₂ i,i₂ i]
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Transfer the scalar comparison through the two local spectral frames. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {P Q : Op ι} {t k c s : ℝ}

/-- Simultaneous diagonal representation suffices for the transfer (eq:ext). -/
theorem Scalar.lift (h : Scalar t k c) (L : Frame P) (R : Frame Q) (e : R.U = L.U)
    (u v : ι → ℂ) :
    ∃ a b C, P *ᵥ a = u ∧ Q *ᵥ b = v ∧ Feasible P Q t k c u v a b C := by
  obtain ⟨a,ha⟩ := L.preimage u
  obtain ⟨b,hb⟩ := R.preimage v
  rw [e] at hb
  obtain ⟨C,hC⟩ := h.arrays L.p R.p L.bound R.bound a b
  have r := R.maps
  rw [e] at r
  refine ⟨L.U *ᵥ a,L.U *ᵥ b,L.U *ᵥ C,(L.maps a).trans ha,(r b).trans hb,?_⟩
  rw [← ha,← hb]
  simp only [Feasible,alt,L.maps,r,← Matrix.mulVec_sub,← Matrix.mulVec_add,
    ← Matrix.mulVec_smul,L.ip,sq_unit L.unit]
  exact hC

/-- The shifted local means have a common basis, with no nondegeneracy assumption on either
unshifted mean (eq:ext). -/
theorem Scalar.product (h : Scalar t k c) {A : Op ι} {B : Op κ}
    (ha : 0 ≤ A) (hu : A ≤ 1) (hb : 0 ≤ B) (hv : B ≤ 1) (hs : 0 < s)
    (u v : ι × κ → ℂ) :
    let L := smooth s (A ⊗ₖ (1 : Op κ))
    let R := smooth s ((1 : Op ι) ⊗ₖ B)
    ∃ a b C, L *ᵥ a = u ∧ R *ᵥ b = v ∧ Feasible L R t k c u v a b C := by
  obtain ⟨P⟩ := frame ha hu hs
  obtain ⟨Q⟩ := frame hb hv hs
  dsimp only
  rw [smooth_left,smooth_right]
  exact h.lift (P.tensor Q.flat) (P.flat.tensor Q) rfl u v
end MIPStar.GapFormal.HalfGap.Exterior
end

/-! Invert the smoothed means on the two tensor factors. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Exterior
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1800000
set_option maxRecDepth 2300
variable {X Y A B ι κ J : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A probability average of the cut projections is an effect (sec:moving). -/
private lemma average_effect (p : Draw X) (P : X → Lens A ι) :
    0 ≤ mix p.w (fun x => (P x).cut) ∧ mix p.w (fun x => (P x).cut) ≤ 1 := by
  let L : Family p ι :=
    ⟨fun x => (P x).cut,fun _ => 0,fun x => ⟨(P x).hermitian,(P x).twice⟩,
      fun _ => Matrix.mulVec_zero _⟩
  exact L.contraction
variable [Nonempty X] [Nonempty Y] {G : Game X Y A B} {price : J → Penalty}
  (S : Exposure G price ι κ) {p : Draw X} {q : Draw Y} {s t k c : ℝ}

/-- Use the two marginal spectral frames to construct one feasible center (sec:moving). -/
lemma local_feasible (hs : 0 < s) (sc : Scalar t k c) :
    let L := left S p
    let R := right S q
    ∃ a b C, smooth s L.M *ᵥ a = p.mean L.U ∧ smooth s R.M *ᵥ b = q.mean R.U ∧
      Feasible (smooth s L.M) (smooth s R.M) t k c (p.mean L.U) (q.mean R.U) a b C := by
  obtain ⟨h₁,h₂⟩ := average_effect p S.P
  obtain ⟨h₃,h₄⟩ := average_effect q S.Q
  dsimp only
  rw [mean_left,mean_right]
  exact sc.product h₁ h₂ h₃ h₄ hs _ _

end MIPStar.GapFormal.HalfGap.Exterior
end
