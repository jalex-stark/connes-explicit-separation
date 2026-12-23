import Connes.HalfGap.Base
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp

/-! The three scalar polynomial tests at exponent 74/5, for both geometries.
No off-line calculation is trusted for the polynomial coefficients. -/
namespace MIPStar.Connes.Dinur.CutoffSlope
open Set
noncomputable section
set_option maxHeartbeats 2600000

def Y (u : ℝ) := 1-1.977+1.977*u

def rise (u : ℝ) := Y u-1+0.122

def base : ℝ := 1.52 / 0.98

def f (u h c : ℝ) := 0.0181+0.274*(Y u)^2/2+0.726*(Y u)^3/3-c*h^2

def df (u h c : ℝ) := 1.977*(0.274*Y u+0.726*(Y u)^2-2*c*h)

def gap (u B h c : ℝ) := B*u^2-u*df u h c+(1-5/37)*f u h c

-- Bernstein expansions on each entire interval.

private theorem start {u : ℝ} (lo : 1/2 ≤ u) (hi : u ≤ 4/5) :
    0 ≤ gap u (price) (0) base := by
  have a : 0 ≤ u-(1/2) := sub_nonneg.mpr lo
  have b : 0 ≤ (4/5)-u := sub_nonneg.mpr hi
  have eq : gap u (price) (0) base =
      (47354134665601/3996000000000)*((4/5)-u)^3 +
      (71421755507789/1665000000000)*((4/5)-u)^2*(u-(1/2)) +
      (71330781172511/1665000000000)*((4/5)-u)*(u-(1/2))^2 +
      (121801504801633/15609375000000)*(u-(1/2))^3 := by
    simp only [gap,df,f,base,Y,price]
    ring
  rw [eq]
  positivity

private theorem toKnot {u : ℝ} (lo : 4/5 ≤ u) (hi : u ≤ 1-w) :
    0 ≤ gap u (height-rising*(1-w)+rising*u) (0) base := by
  have a : 0 ≤ u-(4/5) := sub_nonneg.mpr lo
  have b : 0 ≤ (1-w)-u := sub_nonneg.mpr hi
  have eq : gap u (height-rising*(1-w)+rising*u) (0) base =
      (37918300925794753673289/11814552616375000000000)*((1-w)-u)^3 +
      (99716994323917372114359/9451642093100000000000)*((1-w)-u)^2*(u-(4/5)) +
      (21008867819204622973/2554497863000000000)*((1-w)-u)*(u-(4/5))^2 +
      (41667314213230231323/94516420931000000000)*(u-(4/5))^3 := by
    simp only [gap,df,f,base,Y,w,height,rising]
    ring
  rw [eq]
  positivity

private theorem fromKnot {u : ℝ} (lo : 1-w ≤ u) (hi : u ≤ 1) :
    0 ≤ gap u (height+falling*(1-w)+(-falling)*u) (rise u) base := by
  have a : 0 ≤ u-(1-w) := sub_nonneg.mpr lo
  have b : 0 ≤ (1)-u := sub_nonneg.mpr hi
  have eq : gap u (height+falling*(1-w)+(-falling)*u) (rise u) base =
      (41667314213230231323/8398297000000000000)*((1)-u)^3 +
      (17210195065199765559863/58788079000000000000)*((1)-u)^2*(u-(1-w)) +
      (37628158897306024617/117576158000000000)*((1)-u)*(u-(1-w))^2 +
      (84953945426841/4199148500000)*(u-(1-w))^3 := by
    simp only [gap,df,f,base,rise,Y,w,height,falling]
    ring
  rw [eq]
  positivity

theorem aboveKnot {u c : ℝ} (lo : 1-w ≤ u) (hi : u ≤ 1) (hc : base ≤ c) :
    0 ≤ gap u (height+falling*(1-w)+(-falling)*u) (rise u) c := by
  have a := fromKnot lo hi
  have h : 0 ≤ rise u := by
    unfold w at lo
    unfold rise Y
    linarith only [lo]
  have h' : 0 ≤ 2*1.977*u-(1-5/37)*rise u := by
    unfold w at lo
    unfold rise Y
    linarith only [lo]
  have term := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg h h')
  unfold gap f df at a ⊢
  linarith only [term,a]

/-- Conditions on v = b' in the two smooth parts with positive Y.
The derivative identities are the integrating factor equation
and its derivative. No information below u=1/2 except nonnegativity
and continuity is necessary. -/
def AtPoint (v : ℝ → ℝ) (u h c : ℝ) : Prop :=
  ∃ b d : ℝ, 0 ≤ b ∧ HasDerivAt v d u ∧
    u*v u-5/37*b = f u h c ∧ u*d+(1-5/37)*v u = df u h c

private theorem ceilingAt {u h c B : ℝ} {v : ℝ → ℝ}
    (hp : 0 < u) (hv : AtPoint v u h c)
    (bound : 0 ≤ gap u B h c) :
    ∃ d, HasDerivAt v d u ∧ d ≤ B := by
  obtain ⟨b,d,hb,hd,e,a⟩ := hv
  refine ⟨d,hd,localBound hp (by norm_num) (by norm_num) hb e a ?_⟩
  unfold gap at bound
  linarith only [bound]

theorem penalty {v : ℝ → ℝ} {γ c : ℝ}
    (cont : ContinuousOn v (Icc 0 1)) (pos : ∀ z ∈ Icc 0 1, 0 ≤ v z)
    (gain : γ ≤ v 1) (small : γ ≤ 0.39) (hc : base ≤ c)
    (left : ∀ u ∈ Ioo (1/2) (1-w), AtPoint v u 0 c)
    (right : ∀ u ∈ Ioo (1-w) 1, AtPoint v u (rise u) c)
    {u : ℝ} (hu : u ∈ Icc 0 1) : γ-price*(1-u) ≤ v u := by
  have h : (4:ℝ)/5 < 1-w := by norm_num [w]
  refine secant cont pos gain small ?_ ?_ ?_ hu
  · intro y hy
    obtain ⟨a,b⟩ := hy
    apply ceilingAt (by linarith only [a]) (left y ⟨a,b.trans h⟩)
    simpa [gap,df,f] using start a.le b.le
  · intro y hy
    obtain ⟨a,b⟩ := hy
    apply ceilingAt (by linarith only [a]) (left y ⟨by linarith only [a],b⟩)
    simpa [gap,df,f] using toKnot a.le b.le
  · intro y hy
    exact ceilingAt (by linarith only [h,hy.1]) (right y hy) (aboveKnot hy.1.le hy.2.le hc)

end
end MIPStar.Connes.Dinur.CutoffSlope

/-! A law of three nonnegative failure counts. Each row may choose its
inspection rates and prices of losses independently. The direct-trial
hypotheses refer to that row's inspected event. -/
namespace MIPStar.Connes.Dinur.Sieve
open Real Finset Transfer
set_option maxHeartbeats 2400000

abbrev Count := ℕ × ℕ × ℕ

def total (f : Count) := f.1+f.2.1+f.2.2

def den : ℕ := 10^8

structure Pattern where
  q : ℕ
  a : ℕ
  b : ℕ
  u : ℕ
  v : ℕ
  weight : ℕ

def Pattern.prod (r : Pattern) (f : Count) :=
  r.q^f.1 * r.a^f.2.1 * r.b^f.2.2

def Pattern.units (r : Pattern) (f : Count) :=
  den*f.1+r.u*f.2.1+r.v*f.2.2

def Pattern.Fit (r : Pattern) := r.q ≤ den ∧ r.a ≤ den ∧ r.b ≤ den

noncomputable section

def Pattern.prob (r : Pattern) (f : Count) : ℝ :=
  (r.prod f : ℝ) / den^total f

def Pattern.loss (r : Pattern) (f : Count) : ℝ :=
  (r.units f : ℝ) / den

theorem Pattern.nonneg (r : Pattern) (f : Count) : 0 ≤ r.prob f := by
  unfold prob
  positivity

theorem Pattern.max_one {r : Pattern} (h : r.Fit) (f : Count) :
    r.prob f ≤ 1 := by
  have t : r.prod f ≤ den^total f := by
    unfold total prod
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h.1 _)
      (Nat.pow_le_pow_left h.2.1 _)) (Nat.pow_le_pow_left h.2.2 _)
  unfold prob
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast t

structure Law (s : Finset Count) (p : Count → ℝ) : Prop where
  mem : 0 ∈ s
  pos : ∀ f ∈ s, 0 ≤ p f
  mass : ∑ f ∈ s, p f = 1

structure Row where
  base : Pattern
  gain : ℝ
  slope : ℝ
  offset : ℝ

def Row.pass (c : Row) (s : Finset Count) (p : Count → ℝ) : ℝ :=
  ∑ f ∈ s, p f * c.base.prob f

def Row.loss (c : Row) (s : Finset Count) (p : Count → ℝ) : ℝ :=
  ∑ f ∈ s, p f * c.base.prob f * c.base.loss f

def Row.level (c : Row) (N : ℕ) : ℝ := c.gain*N+c.slope*(1-c.offset)

def Row.eval (c : Row) (N : ℕ) (f : Count) : ℝ :=
  c.base.prob f * c.base.weight * (c.level N - c.base.loss f)

def Row.cost (c : Row) : ℝ := c.base.weight*(c.slope*exp (-c.offset))

def Row.Ok (c : Row) (r : Rates) (a : Price) : Prop :=
  c.base.Fit ∧ 0 ≤ c.slope ∧ Pays r a c.gain c.slope

def Row.Test (c : Row) (N : ℕ) (s : Finset Count) (p : Count → ℝ)
    (r : Rates) (a : Price) : Prop :=
  Nonempty (DirectTrial r a (c.pass s p) (c.pass s p - c.loss s p / N) N)
variable {N : ℕ} {s : Finset Count} {p : Count → ℝ}

theorem price {r : Rates} {a : Price} {c : Row}
    (hn : 0 < N) (counts : Law s p) (lo : 0.49 ≤ p 0)
    (ok : c.Ok r a) (test : c.Test N s p r a) :
    (∑ f ∈ s, p f * c.eval N f) ≤ c.cost := by
  obtain ⟨t⟩ := test
  obtain ⟨fit,hl,paid⟩ := ok
  have pn : 0.49 ≤ c.pass s p := by
    have x : p 0 * c.base.prob 0 ≤ c.pass s p :=
      single_le_sum (f := fun f => p f * c.base.prob f)
        (fun f hf => mul_nonneg (counts.pos f hf) (c.base.nonneg f)) counts.mem
    exact lo.trans (by simpa [Pattern.prob,Pattern.prod,total] using x)
  have hi : c.pass s p ≤ 1 := by
    apply le_trans _ counts.mass.le
    exact sum_le_sum fun f hf => mul_le_of_le_one_right (counts.pos f hf)
      (Pattern.max_one fit f)
  have dn : 0 ≤ c.loss s p := sum_nonneg fun f hf =>
    mul_nonneg (mul_nonneg (counts.pos f hf) (c.base.nonneg f))
      (by unfold Pattern.loss; positivity)
  let w : Trial r a (c.pass s p) (c.pass s p - c.loss s p/N) N :=
    ⟨t.d,0,t.y,0,t.dn,le_rfl,t.yn,by simpa using sqrt_le_sqrt t.cost,
     by simp,by simpa using t.covariance,by simpa using t.entropy⟩
  have h := w.affine paid pn hi (sub_le_self _ (div_nonneg dn (by positivity)))
    (by positivity)
  rw [sub_sub_cancel,div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)] at h
  have e := mul_le_mul_of_nonneg_left
    (CountLaw.tangent c.offset (by linarith : 0 ≤ c.pass s p)) hl
  have u : c.pass s p * c.level N - c.loss s p ≤
        c.slope*exp (-c.offset) := by
    unfold Row.level
    linarith only [e,h]
  apply le_trans _ (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (c.base.weight:ℝ)))
  unfold Row.pass Row.loss
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  exact le_of_eq (sum_congr rfl fun f _ => by unfold Row.eval; ring)

theorem dual {z v b : ℝ} {c d : Row}
    (counts : Law s p)
    (u : (∑ f ∈ s, p f * c.eval N f) ≤ c.cost)
    (w : (∑ f ∈ s, p f * d.eval N f) ≤ d.cost)
    (zero : v ≤ c.eval N 0 + d.eval N 0)
    (positive : ∀ f, f ≠ 0 → z ≤ c.eval N f + d.eval N f)
    (cost : c.cost+d.cost ≤ b) (h : z < v) :
    p 0 ≤ (b-z)/(v-z) := by
  have upper : (∑ f ∈ s, p f * (c.eval N f + d.eval N f)) ≤ b := by
    simp only [mul_add,sum_add_distrib]
    exact (add_le_add u w).trans cost
  have lower : (∑ f ∈ s, (p f*z +
      if f = 0 then p 0*(v-z) else 0)) ≤ b := by
    refine le_trans (sum_le_sum fun f hf => ?_) upper
    by_cases eq : f = 0
    · subst f
      rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_left zero (counts.pos 0 hf)]
    · rw [if_neg eq,add_zero]
      exact mul_le_mul_of_nonneg_left (positive f eq) (counts.pos f hf)
  rw [sum_add_distrib,← sum_mul,counts.mass,sum_ite_eq',if_pos counts.mem] at lower
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith only [lower]

end
end MIPStar.Connes.Dinur.Sieve

/-! Exact lower bounds by a tetrahedral table of natural numbers.
A row stores a lower bound on the intercept scaled by 10^8.
The tail is proved by stepping away from the origin in any coordinate. -/
namespace MIPStar.Connes.Dinur.Sieve
set_option maxHeartbeats 1800000

def checkTo (g : ℕ → Bool) : ℕ → Bool
  | 0 => g 0
  | n+1 => g (n+1) && checkTo g n

theorem checkTo_ok {g : ℕ → Bool} {n j : ℕ} (h : checkTo g n = true) (hj : j ≤ n) :
    g j = true := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero hj] using h
  | succ n ih =>
    rw [checkTo, Bool.and_eq_true] at h
    rcases hj.eq_or_lt with eq | lt
    · exact eq.symm ▸ h.1
    · exact ih h.2 (Nat.le_of_lt_succ lt)

structure Bound where
  base : Pattern
  intercept : ℕ

def Bound.amt (c : Bound) (f : Count) := c.base.prod f * c.base.weight

def Bound.paid (c : Bound) (f : Count) := c.amt f * c.intercept

def Bound.due (c : Bound) (f : Count) := c.amt f * c.base.units f

def Point (c d : Bound) (z : ℕ) (f : Count) : Prop :=
  c.due f+d.due f ≤ c.paid f+d.paid f+z*den^(total f+1)

def grid (c d : Bound) (z t : ℕ) : Bool :=
  checkTo (fun i => checkTo (fun j => checkTo (fun k =>
    let f := (i,j,k)
    decide (c.due f+d.due f ≤ c.paid f+d.paid f+z*den^(total f+1)))
    (t-i-j)) (t-i)) t

theorem inside {c d : Bound} {z t : ℕ} (h : grid c d z t = true)
    (f : Count) (hf : total f ≤ t) : Point c d z f := by
  obtain ⟨i,j,k⟩ := f
  change i+j+k ≤ t at hf
  have a := checkTo_ok h (show i ≤ t by omega)
  have b := checkTo_ok a (show j ≤ t-i by omega)
  have e := checkTo_ok b (show k ≤ t-i-j by omega)
  unfold Point
  exact of_decide_eq_true e

def Safe (m t A q h : ℕ) : Prop :=
  q ≤ den ∧ q*h+den*A+q*(t*m) ≤ den*(t*m)+q*A

def Bound.Ready (c : Bound) (t m : ℕ) : Prop :=
  m ≤ den ∧ m ≤ c.base.u ∧ m ≤ c.base.v ∧
  Safe m t c.intercept c.base.q den ∧
  Safe m t c.intercept c.base.a c.base.u ∧
  Safe m t c.intercept c.base.b c.base.v

inductive Step : Count → Count → Prop
  | line (i j k : ℕ) : Step (i,j,k) (i+1,j,k)
  | last (i j k : ℕ) : Step (i,j,k) (i,j+1,k)
  | cross (i j k : ℕ) : Step (i,j,k) (i,j,k+1)

theorem step_mass {f g : Count} (h : Step f g) : total g = total f + 1 := by
  cases h <;> simp only [total] <;> omega

theorem has_step {g : Count} (h : 0 < total g) : ∃ f, Step f g := by
  obtain ⟨_|i,_|j,_|k⟩ := g
  · simp [total] at h
  · exact ⟨_,.cross 0 0 k⟩
  · exact ⟨_,.last 0 j 0⟩
  · exact ⟨_,.last 0 j (k+1)⟩
  all_goals exact ⟨_,.line _ _ _⟩
variable {t m m' z : ℕ} {c d : Bound} {f g : Count}

theorem advance (h : c.Ready t m) (le : t ≤ total f) (st : Step f g) :
    c.due g + den*c.paid f ≤ den*c.due f + c.paid g := by
  obtain ⟨hd,hu,hv,hq,ha,hb⟩ := h
  have lower : t*m ≤ c.base.units f := by
    apply le_trans (Nat.mul_le_mul_right _ le)
    unfold total Pattern.units
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hd)
      (Nat.mul_le_mul_right _ hu)) (Nat.mul_le_mul_right _ hv)
  have move : ∃ q h, Safe m t c.intercept q h ∧ c.amt g = c.amt f*q ∧
      c.base.units g = c.base.units f+h := by
    cases st with
    | line i j k =>
      refine ⟨_,_,hq,?_,?_⟩
      · simp [Bound.amt,Pattern.prod,pow_succ]; ring
      · simp [Pattern.units]; ring
    | last i j k =>
      refine ⟨_,_,ha,?_,?_⟩
      · simp [Bound.amt,Pattern.prod,pow_succ]; ring
      · simp [Pattern.units]; ring
    | cross i j k =>
      refine ⟨_,_,hb,?_,?_⟩
      · simp [Bound.amt,Pattern.prod,pow_succ]; ring
      · simp [Pattern.units]; ring
  obtain ⟨q,u,⟨fit,hc⟩,e,v⟩ := move
  have key : q*(c.base.units f+u)+den*c.intercept ≤ den*c.base.units f+q*c.intercept := by
    nlinarith only [hc,fit,lower]
  unfold Bound.due Bound.paid
  rw [e,v]
  linarith only [Nat.mul_le_mul_left (c.amt f) key]

theorem extend (h : c.Ready t m) (h' : d.Ready t m')
    (le : t ≤ total f) (st : Step f g) (w : Point c d z f) : Point c d z g := by
  have v := advance h le st
  have v' := advance h' le st
  unfold Point at *
  rw [step_mass st, pow_succ _ (total f+1)]
  linarith only [v,v',Nat.mul_le_mul_left den w]

theorem all_counts (h : c.Ready t m) (h' : d.Ready t m') (w : grid c d z t = true)
    (f : Count) : Point c d z f := by
  suffices ∀ n g, total g ≤ n → Point c d z g from this _ f le_rfl
  intro n
  induction n with
  | zero => exact fun g hg => inside w g (by omega)
  | succ n ih =>
    intro g hg
    by_cases ht : total g ≤ t
    · exact inside w g ht
    obtain ⟨f,st⟩ := has_step (g:=g) (by omega)
    have e := step_mass st
    exact extend h h' (by omega) st (ih f (by omega))

noncomputable section

def Bound.Covers (c : Bound) (a : Row) (N : ℕ) : Prop :=
  c.base = a.base ∧ (c.intercept:ℝ) ≤ den * a.level N

theorem scaled {a : Row} {N : ℕ} (h : c.Covers a N) (f : Count) :
    (c.paid f:ℝ) ≤ c.due f + (den:ℝ)^(total f+1) * a.eval N f := by
  have eq : (den:ℝ)^(total f+1) * a.eval N f =
      (c.amt f:ℝ) * ((den:ℝ)*a.level N-c.base.units f) := by
    unfold Row.eval Pattern.prob Pattern.loss Bound.amt
    rw [h.1,pow_succ]
    push_cast
    have pos : (0:ℝ) < den := by norm_num [den]
    field_simp
  rw [eq]
  unfold Bound.paid Bound.due
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h.2 (by positivity : (0:ℝ) ≤ c.amt f)]

end
end MIPStar.Connes.Dinur.Sieve

/-! Certificates with arbitrarily many inspection rows. Aggregate
the rounded tables cell by cell. Each row still uses the original
single-inspection and eventual monotonicity lemmas. -/
namespace MIPStar.Connes.Dinur.Sieve.Many
open Finset Real Transfer
noncomputable section
set_option maxHeartbeats 2200000

structure Stable (t N : ℕ) (due paid : Count → ℕ) (value : Count → ℝ) : Prop where
  step : ∀ {f g}, t ≤ total f → Step f g →
    due g+den*paid f ≤ den*due f+paid g
  scale : ∀ f, (paid f:ℝ) ≤ due f+(den:ℝ)^(total f+1)*value f
variable {t N z m : ℕ} {u v a b : Count → ℕ} {x y : Count → ℝ}

theorem single {c : Bound} {r : Row} (hc : c.Ready t m) (hr : c.Covers r N) :
    Stable t N c.due c.paid (r.eval N) :=
  ⟨fun {_ _} l s => advance hc l s, scaled hr⟩

theorem add (hx : Stable t N u v x) (hy : Stable t N a b y) :
    Stable t N (fun f => u f+a f) (fun f => v f+b f) (fun f => x f+y f) := by
  constructor
  · intro f g l s
    linarith only [hx.step l s,hy.step l s]
  · intro f
    push_cast
    linarith only [hx.scale f,hy.scale f]

def grid (u v : Count → ℕ) (z t : ℕ) : Bool :=
  checkTo (fun i => checkTo (fun j => checkTo (fun k =>
    let f := (i,j,k)
    decide (u f ≤ v f+z*den^(total f+1))) (t-i-j)) (t-i)) t

theorem inside (h : grid u v z t = true)
    (f : Count) (hf : total f ≤ t) : u f ≤ v f+z*den^(total f+1) := by
  obtain ⟨i,j,k⟩ := f
  change i+j+k ≤ t at hf
  have p := checkTo_ok h (show i ≤ t by omega)
  have q := checkTo_ok p (show j ≤ t-i by omega)
  exact of_decide_eq_true (checkTo_ok q (show k ≤ t-i-j by omega))

theorem all_counts (h : Stable t N u v x) (w : grid u v z t = true)
    (f : Count) : u f ≤ v f+z*den^(total f+1) := by
  suffices ∀ n g, total g ≤ n → u g ≤ v g+z*den^(total g+1) from this _ f le_rfl
  intro n
  induction n with
  | zero => exact fun g hg => inside w g (by omega)
  | succ n ih =>
    intro g hg
    by_cases ht : total g ≤ t
    · exact inside w g ht
    obtain ⟨f,st⟩ := has_step (g:=g) (by omega)
    have e := step_mass st
    have j := h.step (by omega) st
    rw [e,pow_succ _ (total f+1)]
    linarith only [j,Nat.mul_le_mul_left den (ih f (by omega))]

theorem lower (h : Stable t N u v x) (w : grid u v z t = true)
    (f : Count) : -(z:ℝ) ≤ x f := by
  have j : (u f:ℝ) ≤ (v f:ℝ)+z*(den:ℝ)^(total f+1) := by
    exact_mod_cast all_counts h w f
  have p : (0:ℝ) < den := by norm_num [den]
  apply le_of_mul_le_mul_left _ (pow_pos p (total f+1))
  linarith only [j,h.scale f]

theorem dual {s : Finset Count} {p : Count → ℝ} {z v b : ℝ}
    (counts : Law s p) (w : (∑ f ∈ s, p f*x f) ≤ b)
    (h0 : v ≤ x 0) (hl : ∀ f, z ≤ x f) (h : z < v) :
    p 0 ≤ (b-z)/(v-z) := by
  have lb : (∑ f ∈ s, (p f*z+if f = 0 then p 0*(v-z) else 0)) ≤ b := by
    refine le_trans (sum_le_sum fun f hf => ?_) w
    by_cases eq : f = 0
    · subst f
      rw [if_pos rfl]
      linarith only [mul_le_mul_of_nonneg_left h0 (counts.pos 0 hf)]
    · rw [if_neg eq,add_zero]
      exact mul_le_mul_of_nonneg_left (hl f) (counts.pos f hf)
  rw [sum_add_distrib,← sum_mul,counts.mass,sum_ite_eq',if_pos counts.mem] at lb
  rw [le_div_iff₀ (sub_pos.mpr h)]
  linarith only [lb]

end
end MIPStar.Connes.Dinur.Sieve.Many

/-! Dinur/paper/costdirections.tex and costpacked.tex. Interpolate
arbitrary weights on the full grid, keeping each degree at most 14. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.SumTest
open Wire Finset Polynomial
open scoped Polynomial
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
variable (E : Fin 15 ↪ F)

/-- Extend arbitrary grid values by multivariate product interpolation (sec:directions). -/
def extend (f : Grid → F) (z : Point F) := ∑ a, cardinal E a z*f a

/-- The interpolated function has individual degree at most fourteen (sec:directions). -/
lemma degree (f : Grid → F) : Individual 14 (extend E f) := by
  intro j z
  exact Degree.sum (v:=fun a t => cardinal E a (Function.update z j t)*f a)
    (fun a => (cardinal_degree E a j z).mul (Degree.const 0 (f a)))

end MIPStar.GapFormal.ScalePrice.SumTest
end

/-! Dinur/paper/costdirections.tex. Extract top homogeneous parts
by evaluating on x_i t^(i²). Keep a degree bound even when a top
coefficient vanishes at the chosen x. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Polynomial
open scoped Polynomial
namespace Highest
variable {n m : ℕ} {a b : F} {f g : F → F}

/-- Forget the top coefficient and retain the degree bound (sec:directions). -/
lemma degree (h : Highest n a f) : Degree n f := by
  obtain ⟨p,hp,_,he⟩ := h
  exact ⟨p,hp,he⟩

end Highest
end MIPStar.GapFormal.ScalePrice.Codes
end

/-! Scalar inequalities. They take the operator order, the collision
block counts and the guessing bound as hypotheses. -/
namespace MIPStar.Connes.Dinur.Moor
noncomputable section
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000

theorem two_blocks {a b d e x : ℝ} (h : d^2+e^2=x) :
    (a*d+b*e)^2 ≤ (a^2+b^2)*x := by
  rw [← h]
  linarith only [sq_nonneg (a*e-b*d)]

theorem guessing {t r s e η a b c d : ℝ}
    (ht : 0 ≤ t) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : e-η ≤ t*e+a+b+c+d) (ha : a ≤ r*e)
    (hb : b ≤ 2*s*e) (hc : c ≤ 2*s*e)
    (hd : η < e → d ≤ 4*s*e) :
    (1-t-r-8*s)*e ≤ η := by
  by_cases h' : η < e
  · linarith only [h,ha,hb,hc,hd h']
  · linarith only [not_lt.mp h',mul_nonneg ht he,mul_nonneg hr he,mul_nonneg hs he]

theorem feedback { e η v g : ℝ} (he : 0 ≤ e)
    (h : g*e ≤ η) (hv : 1 ≤ v^2*g) : e ≤ v^2*η := by
  linarith only [mul_le_mul_of_nonneg_right hv he,mul_le_mul_of_nonneg_left h (sq_nonneg v)]

theorem prefix_step {r m b y x v a d s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (ha : 0 ≤ a)
    (he : y ≤ v*x) (hm : b ≤ m+s*y+Real.sqrt 2*x)
    (hr : r ≤ d*b+a*y) :
    r ≤ d*m+(d*(Real.sqrt 2+s*v)+v*a)*x := by
  linarith only [hr,mul_le_mul_of_nonneg_left hm hd,mul_le_mul_of_nonneg_left he
    (add_nonneg (mul_nonneg hd hs) ha)]

end
end MIPStar.Connes.Dinur.Moor

/-! A shortened intermediate claim. The two RMS inequalities before
the scalar update use the same operator proof as the polynomial hash.
The uniform multiplier may be the next sum-check challenge. -/
namespace MIPStar.Connes.Dinur.Quartz
noncomputable section
open Finset

/-- Count collisions by pulling the kernel back along a field permutation.
The additive map can have an arbitrary target abelian group. -/
theorem collision {K H : Type*} [Field K] [Fintype K] [AddCommGroup H]
    [DecidableEq H] (π : K →+ H) {x y : K} (h : x ≠ y) :
    (∑ z : K, if π (z*x) = π (z*y) then (1 : ℕ) else 0) =
      ∑ w : K, if π w = 0 then (1 : ℕ) else 0 := by
  apply Fintype.sum_equiv (Equiv.mulRight₀ (x-y) (sub_ne_zero.mpr h))
  intro z
  change _ = if π (z*(x-y)) = 0 then (1 : ℕ) else 0
  simp only [mul_sub, map_sub, sub_eq_zero]

end
end MIPStar.Connes.Dinur.Quartz

/-! Dinur/paper/costbatch.tex and costweighted.tex, eq:finalbatch. Trace on the reduced density
is the unnormalized form of the local operator. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ τ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι]
  [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]
variable (v : ι × κ → ℂ)
open HS Decoder

omit [DecidableEq ι] [DecidableEq κ] in
/-- Trace of the reduced density is the squared norm (eq:finalbatch). -/
lemma mass : tr (density v) = N₂ v := by
  rw [density,rotate]
  exact rect_sq v

end Channel
end MIPStar.GapFormal.ScalePrice
end
