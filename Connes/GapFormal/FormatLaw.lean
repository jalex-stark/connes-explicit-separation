import Connes.Dinur.SecantPacking
import Connes.GapFormal.InspectionCap
import Connes.GapFormal.Menu
import Connes.GapFormal.Tables

/-! Dinur/paper/costrest.tex eq:inspect. The posterior of an active
trial is defined on visible pairs, with zero on null pairs. The square
of its conditional skip probability is paid by the published variance. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000

variable {X D : Type} [Fintype X]

namespace Menu

variable (m : Menu X)

/-- The active component is bounded above by the physical pair weight. -/
lemma act_le (z) : m.act z ≤ m.raw 1 z := by
  rw [raw,one_mul]
  exact le_add_of_nonneg_right (m.idle_nn _)

/-- Posterior probability of an active comparison at the observed pair. -/
def active : Active X X where
  prob x y := m.act (x,y) / m.raw 1 (x,y)
  bounds _ _ := ⟨div_nonneg (m.act_nn _) (m.raw_nn zero_le_one _),
    div_le_one_of_le₀ (m.act_le _) (m.raw_nn zero_le_one _)⟩

/-- Multiplying the posterior by the visible weight recovers the active weight. -/
lemma activated (z : X × X) : m.raw 1 z * m.active.prob z.1 z.2 = m.act z := by
  by_cases h : m.raw 1 z = 0
  · rw [h,zero_mul]
    exact le_antisymm (m.act_nn z) ((m.act_le z).trans_eq h)
  exact mul_div_cancel₀ _ h

/-- Conditional probability that a visible pair escapes inspection. -/
def probSkip (q : ℝ) (z : X × X) := Coin.skip q (m.active.prob z.1 z.2)

/-- Applying the conditional skip probability gives exactly the discounted pair weight. -/
lemma after_skip (q : ℝ) (z : X × X) : m.raw 1 z * m.probSkip q z = m.raw q z := by
  rw [probSkip,Coin.skip,mul_add,mul_sub,mul_one,mul_left_comm _ q,m.activated]
  unfold raw
  ring

/-- On the physical game use the posterior average. It has the same first moment and at most the
second moment before forgetting the role. -/
lemma skip_square (q : ℝ) (z : X × X) :
    m.raw 1 z * (m.probSkip q z)^2 ≤ m.raw (q^2) z := by
  let t := m.active.prob z.1 z.2
  have he : (Coin.skip q t)^2 ≤ Coin.skip (q^2) t := by
    have b := m.active.bounds z.1 z.2
    have h : 0 ≤ t*(1-t)*(1-q)^2 :=
      mul_nonneg (mul_nonneg b.1 (sub_nonneg.mpr b.2)) (sq_nonneg _)
    unfold Coin.skip
    linarith only [h]
  exact (mul_le_mul_of_nonneg_left he (m.raw_nn zero_le_one z)).trans_eq (m.after_skip _ z)

variable (V : X → X → D → D → Bool)

/-- The actual verifier uses the undiminished active roles. -/
abbrev physical := m.game V 1 zero_le_one

/-- Identify the fresh game with the law of an uninspected coordinate. -/
theorem skipLaw {q : ℝ} (hq : 0 ≤ q) :
    SkipLaw (m.physical V) (m.game V q hq) m.active q (W.U q) := by
  refine ⟨(m.total V q hq).trans_ne (W.U_pos hq).ne',?_⟩
  intro x y
  rw [physical,m.pair,m.pair,W.total,div_one]
  exact congrArg (· / W.U q) (m.after_skip q (x,y)).symm

/-- The tilt in the actual original distribution, including the skip coin. -/
def tilt (s : X → Style) (q : ℝ) (x y : X) := m.probSkip q (x,y) * W.mid q (s x) (s y)

/-- Transfer the visible tilt average to the raw discounted integral. -/
theorem average_tilt (s : X → Style) (q : ℝ) (f : X → X → ℝ) :
    avg (m.physical V) (fun x y => m.tilt s q x y*f x y) =
      m.integrate q (fun z => W.mid q (s z.1) (s z.2) * f z.1 z.2) := by
  rw [physical,avg_game,W.total,div_one]
  refine sum_congr rfl fun z _ => ?_
  simp only [tilt,← mul_assoc,m.after_skip]

/-- Bound the visible second moment using the undisclosed role. -/
theorem average_sq (s : X → Style) (q : ℝ) :
    avg (m.physical V) (fun x y => (m.tilt s q x y)^2) ≤
      m.integrate (q^2) (fun z => (W.mid q (s z.1) (s z.2))^2) := by
  rw [physical,avg_game,W.total,div_one]
  refine sum_le_sum fun z _ => ?_
  dsimp only
  rw [tilt,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (m.skip_square q z) (sq_nonneg _)

end Menu

/-! Dinur/paper/costrest.tex. Transport format-specific expectations
under the remaining law back to the independent one-prompt marginal (sec:inspect). -/
section
open scoped Classical

namespace Menu

variable (m : Menu X) (s : X → Style)

/-- On the support of a conditional draw the corresponding format is known. -/
def Typed : Prop := ∀ i x, (m.side i).w x ≠ 0 → s x = i

variable {m s} {q : ℝ}

/-- Factor a style-dependent multiplier out of an expectation on that style. -/
lemma Typed.apply (h : m.Typed s) (i : Style) (f : Style → ℝ) (v : X → ℝ) :
    (m.side i).E (fun x => f (s x)*v x) = f i*(m.side i).E v := by
  rw [← Draw.scale]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : (m.side i).w x = 0
  · simp [hx]
  · simp [h i x hx]

/-- A style observable is constant on its designated prompt law. -/
lemma Typed.const (h : m.Typed s) (i : Style) (f : Style → ℝ) :
    (m.side i).E (fun x => f (s x)) = f i := by
  simpa only [mul_one,Draw.const] using h.apply i f (fun _ => 1)

/-- Change of marginal on either side. The tilt is the derivative for the unnormalized skip law,
so no normalization factor appears here. -/
theorem Typed.transport (h : m.Typed s) (hq : 0 < q) (v : X → ℝ) :
    let f := fun x => W.d q (s x)*v x
    W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f = m.ν.E v := by
  simp only [h.apply,← mul_assoc,W.apply_density hq,nu_E,W.ν,zero_mul,add_zero]

/-- Transport the left tilted marginal to the independent prompt law. -/
theorem Typed.left (h : m.Typed s) (v : m.Valid) (hq : 0 < q) (f : X → ℝ) :
    m.integrate q (fun z => W.d q (s z.1)*f z.1) = m.ν.E f :=
  (m.left v q (fun x => W.d q (s x)*f x)).trans (h.transport hq f)

/-- Transport the right tilted marginal to the independent prompt law. -/
theorem Typed.right (h : m.Typed s) (v : m.Valid) (hq : 0 < q) (f : X → ℝ) :
    m.integrate q (fun z => W.d q (s z.2)*f z.2) = m.ν.E f :=
  (m.right v q (fun x => W.d q (s x)*f x)).trans (h.transport hq f)

/-- The observable tilt has unit mean under physical play. -/
theorem Typed.mean (h : m.Typed s) (v : m.Valid) (hq : 0 < q) (V : X → X → D → D → Bool) :
    avg (m.physical V) (m.tilt s q) = 1 := by
  have he := m.average_tilt V s q (fun _ _ => 1)
  have hl := h.left v hq (fun _ => 1)
  have hr := h.right v hq (fun _ => 1)
  simp only [mul_one,Draw.const] at he hl hr
  rw [he]
  unfold integrate W.mid
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  unfold integrate at hl hr
  rw [hl,hr]
  norm_num

/-- A positive-mass sample from a style distribution has that style. -/
private lemma from_one {Y : Type} [Fintype Y] {p : Draw Y} {g : Y → X} {i : Style}
    (h : m.Typed s) (w : ∀ f, p.E (fun z => f (g z)) = (m.side i).E f)
    (z : Y) (hz : p.w z ≠ 0) : s (g z) = i := by
  apply h i
  intro he
  have key := w (fun x => if x = g z then 1 else 0)
  have e : 0 < p.E (fun y => if g y = g z then 1 else 0) := by
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f:=fun y => p.w y*(if g y = g z then 1 else 0)) ?_ (mem_univ z))
    · simpa using lt_of_le_of_ne (p.pos z) (Ne.symm hz)
    · intro y _
      dsimp only
      split <;> simp [p.pos]
  exact (lt_irrefl (0:ℝ)) (e.trans_eq (key.trans (by simp [Draw.E,he])))

/-- Evaluate a style-pair observable on a draw with the specified marginals. -/
lemma Typed.joint (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (marg : Marginals p (m.side i) (m.side j)) (f : Style → Style → ℝ) :
    p.E (fun z => f (s z.1) (s z.2)) = f i j := by
  rw [← p.const (f i j)]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : p.w z = 0
  · simp [he]
  · simp [from_one (g:=Prod.fst) h marg.left z he,from_one (g:=Prod.snd) h marg.right z he]

/-- The squared symmetric density is unchanged by fair orientation. -/
lemma Typed.joint_mid (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (marg : Marginals p (m.side i) (m.side j)) (q : ℝ) :
    (fair p).E (fun z => W.mid q (s z.1) (s z.2) ^ 2) = W.mid q i j ^ 2 := by
  rw [fair_E,h.joint marg (fun i j => W.mid q i j ^ 2)]
  have e := h.joint marg (fun i j => W.mid q j i ^ 2)
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  rw [e]
  unfold W.mid
  ring

end Menu
end

/-! Exact second moment of the role tilt before
forgetting the hidden role, then the bound for the actual sampler (sec:inspect). -/
namespace Menu.Typed

variable {m : Menu X} {s : X → Style} (h : m.Typed s) (v : m.Valid) (q : ℝ)

include h

omit h in
/-- Evaluate the second moment of the average of two independent draws. -/
private lemma mean_square (p : Draw X) (f : X → ℝ) :
    (p.product p).E (fun z => ((f z.1 + f z.2)/2)^2) =
      (p.E (fun x => f x ^ 2) + p.E f ^ 2)/2 := by
  have e (x y : ℝ) : ((x+y)/2)^2 = (1/4)*(x^2 + 2*x*y + y^2) := by ring
  simp only [Draw.product_E,e,Draw.scale,Draw.add,Draw.const,Draw.scale',sq]
  ring

/-- The second moment for two independent prompts reduces to the style moment. -/
lemma independent_second : m.independent.E (fun z => W.mid q (s z.1) (s z.2)^2) =
    W.moment q := by
  rw [independent]
  have e := mean_square m.ν (fun x => W.d q (s x))
  rw [nu_E,nu_E] at e
  simp only [h.const _ (W.d q),h.const _ (fun i => W.d q i ^ 2)] at e
  exact e

include v
/-- Evaluate the second moment before averaging out the hidden roles. -/
lemma exact_second :
    m.integrate (q^2) (fun z => W.mid q (s z.1) (s z.2)^2) = W.second q := by
  have hm : Marginals (fair m.B) (m.side .full) (m.side .full) :=
    ⟨v.b,fun f => (fair_swap m.B (fun z => f z.1)).trans (v.b f)⟩
  rw [expand,h.joint_mid v.p,h.joint_mid v.j,h.joint_mid v.a,h.joint_mid v.c,
    h.joint hm (fun i j => W.mid q i j^2),h.joint_mid v.i,h.independent_second]
  unfold W.second
  ring

variable (V : X → X → D → D → Bool)

/-- The covariance budget is for this exact prompt pair. -/
theorem centered [Fintype D] (hq : 0 < q) :
    avg (m.physical V) (fun x y => (1-m.tilt s q x y)^2) ≤ W.second q - 1 := by
  let G := m.physical V
  have hn : G.total ≠ 0 := by unfold G physical; rw [m.total,W.total]; norm_num
  have he := m.average_sq V s q
  rw [h.exact_second v q] at he
  have hm := h.mean v hq V
  have ec := center_sq G hn (m.tilt s q)
  rw [hm,one_pow] at ec
  simp_rw [show ∀ u : ℝ, (1-u)^2 = (u-1)^2 by intro u; ring]
  exact ec.trans_le (sub_le_sub he le_rfl)

/-- The exact rate constants from SecantRun suffice for the visible tilt. -/
theorem row [Fintype D] (i : Fin 3) :
    avg (m.physical V) (fun x y => (1-m.tilt s (SecantRun.cuts i).q x y)^2) ≤
      (SecantRun.rates i).var :=
  (h.centered v _ V (rowSigns i).1).trans (W.row_variance i)

end Menu.Typed

/-! Dinur/paper/costscaleprice.tex. Derive the 23 marginal weights of
SecantPacking from the specified test probabilities, including the
revised line/batch split and the uniform choice of prefix stage (sec:scaleprice). -/
open SecantRun
open scoped Classical

/-- Full and prefix widths are common to the two endpoint types. -/
def style (i : Format) : Style :=
  if i.val = 0 ∨ i.val = 21 then .line else if i.val = 1 ∨ i.val = 22 then .batch else
    if i.val = 2 then .full else .short

/-- Probability of a particular format within its assigned style. -/
def fraction : Style → ℝ
  | .line => 1/2
  | .batch => 1/2
  | .full => 1
  | .short => 1/18

/-- Distribution of the physical formats conditional on a style. -/
def profile (s : Style) (i : Format) := if style i = s then fraction s else 0

/-- Recover all 23 prescribed marginal probabilities from the four styles. -/
lemma physical_width (i : Format) :
    W.h 1 .line*profile .line i + W.h 1 .batch*profile .batch i +
      W.h 1 .full*profile .full i + W.h 1 .short*profile .short i = marginal i := by
  let rep : Style → Format
    | .line => 0
    | .batch => 1
    | .full => 2
    | .short => 3
  have e : marginal i = marginal (rep (style i)) := by fin_cases i <;> rfl
  rw [e]
  unfold profile
  cases style i <;> simp [rep,W.h,fraction,marginal,SecantRun.weights] <;>
    norm_num [W.P,W.J,W.A,W.I,W.C,W.B,W.L,W.R,W.u,W.F,W.both]

namespace Menu
variable (m : Menu X) (f : X → Format)

/-- The only remaining format checks are conditional on each of four single-prompt laws. -/
def Profile : Prop := ∀ s i, (m.side s).E (fun x => if f x = i then 1 else 0) = profile s i

variable {m f} (h : m.Profile f)
include h

/-- A correct format profile implies support on the indicated style. -/
theorem Profile.typed : m.Typed (fun x => style (f x)) := by
  intro s x hx
  have e := h s (f x)
  by_contra ne
  rw [profile,if_neg ne] at e
  have hpos : 0 < (m.side s).E (fun y => if f y = f x then 1 else 0) := by
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f:=fun y => (m.side s).w y * (if f y = f x then 1 else 0)) ?_ (mem_univ x))
    · simpa using lt_of_le_of_ne ((m.side s).pos x) (Ne.symm hx)
    · intro y _
      dsimp only
      split <;> simp [(m.side s).pos y]
  exact hpos.ne e.symm

variable (v : m.Valid) (V : X → X → D → D → Bool)
include v

/-- Both players see precisely the stipulated distribution of widths. -/
theorem Profile.both :
    push (fun z : X × X => (m.physical V).μ z.1 z.2) (fun z => f z.1) = marginal ∧
    push (fun z : X × X => (m.physical V).μ z.1 z.2) (fun z => f z.2) = marginal := by
  unfold Profile at h
  constructor <;> funext i
  · have e := m.left v 1 (fun x => if f x = i then 1 else 0)
    simp only [h,physical_width] at e
    simpa only [push,physical,m.pair,W.total,div_one,integrate,mul_ite,mul_one,mul_zero] using e
  · have e := m.right v 1 (fun x => if f x = i then 1 else 0)
    simp only [h,physical_width] at e
    simpa only [push,physical,m.pair,W.total,div_one,integrate,mul_ite,mul_one,mul_zero] using e

end Menu

end MIPStar.GapFormal.ScalePrice
