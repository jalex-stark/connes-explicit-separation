import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.Samples

/-! Dinur/paper/costrest.tex sec:sieve and costlindenprice.tex. Integrate
out all roles and define the actual question-pair game. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap)
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]
namespace Menu
variable (m : Menu X)

/-- Visible weight contributed by the five active roles (sec:sieve). -/
def cut (q : Schedule) (z : X × X) :=
  q .common*W.P*(fair m.P).w z + q .common*W.J*(fair m.J).w z +
      q .left*W.A*(fair m.A).w z +
    q .common*W.C*(fair m.C).w z + q .right*W.B*(fair m.B).w z

/-- Visible weight of the pilot and independent draws (sec:sieve). -/
def idle (z : X × X) := W.I*(fair m.I).w z + W.ind*m.independent.w z

/-- Visible pair weight after discounting the active roles (sec:sieve). -/
def raw (q : Schedule) (z : X × X) := m.cut q z + m.idle z

/-- Unnormalized expectation under the discounted law (sec:sieve). -/
def integrate (q : Schedule) (f : X × X → ℝ) := ∑ z, m.raw q z * f z

/-- Active pair weights are nonnegative (sec:sieve). -/
lemma cut_nn {q : Schedule} (hq : 0 ≤ q) (z) : 0 ≤ m.cut q z := by
  obtain ⟨p,j,_,a,c,b,_⟩ := W.positive
  have t {d : ℝ} (hd : 0 < d) (i : Band) (e : Draw (X × X)) :
      0 ≤ q i*d*(fair e).w z := mul_nonneg (mul_nonneg (hq i) hd.le) ((fair _).pos _)
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (t p _ _) (t j _ _))
    (t a _ _)) (t c _ _)) (t b _ _)

/-- Idle pair weights are nonnegative (sec:sieve). -/
lemma idle_nn (z) : 0 ≤ m.idle z := by
  obtain ⟨_,_,i,_,_,_,_,_,_,h,_⟩ := W.positive
  exact add_nonneg (mul_nonneg i.le ((fair _).pos _)) (mul_nonneg h.le (m.independent.pos _))

/-- A nonnegative active multiplier gives nonnegative visible weights (sec:sieve). -/
lemma raw_nn {q : Schedule} (hq : 0 ≤ q) (z) : 0 ≤ m.raw q z :=
  add_nonneg (m.cut_nn hq _) (m.idle_nn _)

/-- Separate all oriented role expectations from the independent part (sec:sieve). -/
theorem expand (q : Schedule) (f : X × X → ℝ) :
    m.integrate q f =
      q .common*W.P*(fair m.P).E f + q .common*W.J*(fair m.J).E f +
      q .left*W.A*(fair m.A).E f +
        q .common*W.C*(fair m.C).E f + q .right*W.B*(fair m.B).E f +
      (W.I*(fair m.I).E f + W.ind*m.independent.E f) := by
  simp only [integrate,raw,cut,idle,Draw.E,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Summing the visible weights gives the prescribed normalization (sec:sieve). -/
theorem normal (q : Schedule) : ∑ z, m.raw q z = W.U q := by
  simpa only [integrate,mul_one,Draw.const,W.U,add_assoc] using m.expand q (fun _ => 1)

/-- Exchanging players leaves the integrated observable unchanged (sec:sieve). -/
lemma reverse (q : Schedule) (f : X × X → ℝ) :
    m.integrate q (fun z => f z.swap) = m.integrate q f := by
  simp only [expand,fair_swap,ind_swap]

/-- Compute the first marginal as a weighted sum over styles (sec:sieve). -/
lemma left (h : m.Valid) (q : Schedule) (f : X → ℝ) :
    m.integrate q (fun z => f z.1) =
      W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f := by
  have e : W.ind*m.ν.E f = W.L*(m.side .line).E f +
      W.R*(m.side .batch).E f + W.F*(m.side .full).E f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hn,_⟩ := W.positive
    rw [nu_E,W.ν,W.ν,W.ν,mul_add,mul_add,← mul_assoc,← mul_assoc W.ind (W.R/W.ind),
      ← mul_assoc W.ind (W.F/W.ind),mul_div_cancel₀ _ hn.ne',mul_div_cancel₀ _ hn.ne',
      mul_div_cancel₀ _ hn.ne']
  rw [expand,h.p.fair_left,h.j.fair_left,h.a.fair_left,h.c.fair_left,h.b,h.i.fair_left,
    ind_left,e]
  simp only [W.h]
  ring

/-- Compute the second marginal using symmetry of the orientation (sec:sieve). -/
lemma right (h : m.Valid) (q : Schedule) (f : X → ℝ) :
    m.integrate q (fun z => f z.2) =
      W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f :=
  (m.reverse q (fun z => f z.1)).trans (m.left h q f)

/-- Game with no role tags. The physical law uses q = 1 (sec:sieve). -/
def game (V : X → X → D → D → Bool) (q : Schedule) (hq : 0 ≤ q) : Game X X D D where
  w x y := m.raw q (x,y)
  w_nonneg _ _ := m.raw_nn hq _
  V := V
variable (V : X → X → D → D → Bool) (q : Schedule) (hq : 0 ≤ q)

/-- The game total is the remaining slot mass (sec:sieve). -/
theorem total : (m.game V q hq).total = W.U q := by
  simpa only [Game.total,game,Fintype.sum_prod_type] using m.normal q

/-- Normalize the visible pair weights to obtain the game law (sec:sieve). -/
theorem pair : ∀ x y, (m.game V q hq).μ x y = m.raw q (x,y) / W.U q := by
  intro x y
  rw [Game.μ,m.total]
  rfl

/-- Divide an integrated payoff by the slot mass to obtain its game expectation (sec:sieve). -/
theorem avg_game (f : X → X → ℝ) :
    avg (m.game V q hq) f = m.integrate q (fun z => f z.1 z.2) / W.U q := by
  simp only [avg,m.pair,integrate,Fintype.sum_prod_type,div_mul_eq_mul_div,sum_div]

end Menu
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costrest.tex. Transport format-specific expectations
under the remaining law back to the independent one-prompt marginal. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap)
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]
open scoped Classical
namespace Menu
variable (m : Menu X) (s : X → Style)

/-- On the support of a conditional draw the corresponding format is known (sec:sieve). -/
def Typed : Prop := ∀ i x, (m.side i).w x ≠ 0 → s x = i
variable {m s} {q : Schedule}

/-- Factor a style-dependent multiplier out of an expectation on that style (sec:sieve). -/
lemma Typed.apply (h : m.Typed s) (i : Style) (f : Style → ℝ) (v : X → ℝ) :
    (m.side i).E (fun x => f (s x)*v x) = f i*(m.side i).E v := by
  rw [← Draw.scale]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : (m.side i).w x = 0
  · simp [hx]
  · simp [h i x hx]

/-- A style observable is constant on its designated prompt law (sec:sieve). -/
lemma Typed.const (h : m.Typed s) (i : Style) (f : Style → ℝ) :
    (m.side i).E (fun x => f (s x)) = f i := by
  simpa only [mul_one,Draw.const] using h.apply i f (fun _ => 1)

/-- A positive-mass sample from a style distribution has that style (sec:sieve). -/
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

/-- Evaluate a style-pair observable on a draw with the specified marginals (sec:sieve). -/
lemma Typed.joint (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (marg : ScalePrice.Marginals p (m.side i) (m.side j)) (f : Style → Style → ℝ) :
    p.E (fun z => f (s z.1) (s z.2)) = f i j := by
  rw [← p.const (f i j)]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : p.w z = 0
  · simp [he]
  · simp [from_one (g:=Prod.fst) h marg.left z he,from_one (g:=Prod.snd) h marg.right z he]

/-- The squared symmetric density is unchanged by fair orientation (sec:sieve). -/
lemma Typed.joint_mid (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (marg : ScalePrice.Marginals p (m.side i) (m.side j)) (q : Schedule) :
    (fair p).E (fun z => W.mid q (s z.1) (s z.2) ^ 2) = W.mid q i j ^ 2 := by
  rw [fair_E,h.joint marg (fun i j => W.mid q i j ^ 2)]
  have e := h.joint marg (fun i j => W.mid q j i ^ 2)
  dsimp only [Prod.fst_swap,Prod.snd_swap]
  rw [e]
  unfold W.mid
  ring

/-- The styles reveal which fee to use if this was a checked comparison. -/
def band : Style → Style → Band
  | .line,.full | .full,.line => .left
  | .full,.full => .right
  | _,_ => .common

def classify (s : X → Style) (x y : X) := band (s x) (s y)

private lemma fair_band (h : m.Typed s) {p : Draw (X × X)} {i j : Style}
    (e : ScalePrice.Marginals p (m.side i) (m.side j))
    (z : X × X) (q : Schedule) :
    q (classify s z.1 z.2) * (fair p).w z = q (band i j) * (fair p).w z := by
  have t (x : X × X) : q (classify s x.1 x.2) * p.w x = q (band i j) * p.w x := by
    by_cases he : p.w x = 0
    · simp [he]
    · rw [classify,from_one (g:=Prod.fst) h e.left x he,from_one (g:=Prod.snd) h e.right x he]
  have symm : ∀ i j, band i j = band j i := by intro x y; cases x <;> cases y <;> rfl
  have u := t z.swap
  simp only [classify,Prod.fst_swap,Prod.snd_swap] at u
  rw [symm (s z.2)] at u
  simp only [fair,← mul_div_assoc,mul_add,t z]
  rw [classify,u]

theorem Typed.balance (h : m.Typed s) (v : m.Valid) (q : Schedule) (z : X × X) :
    q (classify s z.1 z.2)*m.cut 1 z = m.cut q z := by
  have hm : ScalePrice.Marginals (fair m.B) (m.side .full) (m.side .full) :=
    ⟨v.b,fun f => (fair_swap m.B (fun z => f z.1)).trans (v.b f)⟩
  have bb : q (classify s z.1 z.2)*(fair m.B).w z = q .right*(fair m.B).w z := by
    by_cases he : (fair m.B).w z = 0
    · simp [he]
    · rw [classify,from_one (g:=Prod.fst) h hm.left z he,
        from_one (g:=Prod.snd) h hm.right z he]
      rfl
  simp only [cut,Pi.one_apply,one_mul,mul_add,mul_left_comm (q (classify s z.1 z.2)) W.P,
    mul_left_comm (q (classify s z.1 z.2)) W.J,mul_left_comm (q (classify s z.1 z.2)) W.A,
    mul_left_comm (q (classify s z.1 z.2)) W.C,mul_left_comm (q (classify s z.1 z.2)) W.B]
  rw [fair_band h v.p,fair_band h v.j,fair_band h v.a,fair_band h v.c,bb]
  simp only [band]
  ring

end Menu
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costrest.tex sec:sieve. The posterior of an active
trial is defined on visible pairs, with zero on null pairs. The square
of its conditional skip probability is paid by the published variance. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap Active SkipLaw)
open ScalePrice.Coin
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]
namespace Menu
variable (m : Menu X)

/-- The active component is bounded above by the physical pair weight (sec:sieve). -/
lemma act_le (z) : m.cut 1 z ≤ m.raw 1 z := by
  rw [raw]
  exact le_add_of_nonneg_right (m.idle_nn _)

/-- Posterior probability of an active comparison at the observed pair (sec:sieve). -/
def active : Active X X where
  prob x y := m.cut 1 (x,y) / m.raw 1 (x,y)
  bounds _ _ := ⟨div_nonneg (m.cut_nn unit_nn _) (m.raw_nn unit_nn _),
    div_le_one_of_le₀ (m.act_le _) (m.raw_nn unit_nn _)⟩

/-- Multiplying the posterior by the visible weight recovers the active weight (sec:sieve). -/
lemma activated (z : X × X) : m.raw 1 z * m.active.prob z.1 z.2 = m.cut 1 z := by
  by_cases h : m.raw 1 z = 0
  · rw [h,zero_mul]
    exact le_antisymm (m.cut_nn unit_nn z) ((m.act_le z).trans_eq h)
  exact mul_div_cancel₀ _ h

/-- Conditional probability that a visible pair escapes inspection (sec:sieve). -/
def probSkip (s : X → Style) (q : Schedule) (z : X × X) :=
  ScalePrice.Coin.skip (q (classify s z.1 z.2)) (m.active.prob z.1 z.2)
variable {s : X → Style} (h : m.Typed s) (v : m.Valid)
include h v

/-- Applying the conditional skip probability gives exactly the discounted pair weight
(sec:sieve). -/
lemma after_skip (q : Schedule) (z : X × X) : m.raw 1 z * m.probSkip s q z = m.raw q z := by
  rw [probSkip,ScalePrice.Coin.skip,mul_add,mul_sub,mul_one,
    mul_left_comm _ (q (classify s z.1 z.2)),m.activated,h.balance v]
  unfold raw
  ring

/-- On the physical game use the posterior average. It has the same first moment and at most the
second moment before forgetting the role (sec:sieve). -/
lemma skip_square (q : Schedule) (z : X × X) :
    m.raw 1 z * (m.probSkip s q z)^2 ≤ m.raw (q^2) z := by
  let t := m.active.prob z.1 z.2
  have he : (ScalePrice.Coin.skip (q (classify s z.1 z.2)) t)^2 ≤
      ScalePrice.Coin.skip ((q (classify s z.1 z.2))^2) t := by
    have b := m.active.bounds z.1 z.2
    have h : 0 ≤ t*(1-t)*(1-q (classify s z.1 z.2))^2 :=
      mul_nonneg (mul_nonneg b.1 (sub_nonneg.mpr b.2)) (sq_nonneg _)
    unfold ScalePrice.Coin.skip
    linarith only [h]
  refine (mul_le_mul_of_nonneg_left he (m.raw_nn unit_nn z)).trans_eq ?_
  simpa only [probSkip,Pi.pow_apply] using m.after_skip h v (q^2) z
variable (V : X → X → D → D → Bool)

/-- The actual verifier uses the undiminished active roles (sec:sieve). -/
abbrev physical := m.game V 1 unit_nn

/-- Identify the fresh game with the law of an uninspected coordinate (sec:sieve). -/
theorem skipLaw (r : Sieve.Pattern) (hr : r.Fit) (hq : 0 ≤ rate r) :
    SkipLaw (m.physical V) (m.game V (rate r) hq) (thin m.active (classify s) r hr) 0
      (W.U (rate r)) := by
  refine ⟨(m.total V _ hq).trans_ne (W.U_pos hq).ne',?_⟩
  intro x y
  rw [physical,m.pair,m.pair,W.total,div_one,skipped]
  exact congrArg (· / W.U (rate r)) (m.after_skip h v (rate r) (x,y)).symm

/-- The tilt in the actual original distribution, including the skip coin (sec:sieve). -/
def tilt (s : X → Style) (q : Schedule) (x y : X) := m.probSkip s q (x,y) * W.mid q (s x) (s y)

/-- Transfer the visible tilt average to the raw discounted integral (sec:sieve). -/
theorem average_tilt (q : Schedule) (f : X → X → ℝ) :
    GapFormal.avg (m.physical V) (fun x y => m.tilt s q x y*f x y) =
      m.integrate q (fun z => W.mid q (s z.1) (s z.2) * f z.1 z.2) := by
  rw [physical,avg_game,W.total,div_one]
  refine sum_congr rfl fun z _ => ?_
  simp only [tilt,← mul_assoc,m.after_skip h v]

/-- Bound the visible second moment using the undisclosed role (sec:sieve). -/
theorem average_sq (q : Schedule) :
    GapFormal.avg (m.physical V) (fun x y => (m.tilt s q x y)^2) ≤
      m.integrate (q^2) (fun z => (W.mid q (s z.1) (s z.2))^2) := by
  rw [physical,avg_game,W.total,div_one]
  refine sum_le_sum fun z _ => ?_
  dsimp only
  rw [tilt,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (m.skip_square h v q z) (sq_nonneg _)

end Menu
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costrest.tex. Transport format-specific expectations
under the remaining law back to the independent one-prompt marginal. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap)
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]
open scoped Classical
namespace Menu
variable {m : Menu X} {s : X → Style} {q : Schedule}

/-- Change of marginal on either side. The tilt is the derivative for the unnormalized skip law,
so no normalization factor appears here (sec:sieve). -/
theorem Typed.transport (h : m.Typed s) (hq : Strong q) (v : X → ℝ) :
    let f := fun x => W.d q (s x)*v x
    W.h q .line*(m.side .line).E f + W.h q .batch*(m.side .batch).E f +
        W.h q .full*(m.side .full).E f + W.h q .short*(m.side .short).E f = m.ν.E v := by
  simp only [h.apply,← mul_assoc,W.apply_density hq,nu_E,W.ν,zero_mul,add_zero]

/-- Transport the left tilted marginal to the independent prompt law (sec:sieve). -/
theorem Typed.left (h : m.Typed s) (v : m.Valid) (hq : Strong q) (f : X → ℝ) :
    m.integrate q (fun z => W.d q (s z.1)*f z.1) = m.ν.E f :=
  (m.left v q (fun x => W.d q (s x)*f x)).trans (h.transport hq f)

/-- Transport the right tilted marginal to the independent prompt law (sec:sieve). -/
theorem Typed.right (h : m.Typed s) (v : m.Valid) (hq : Strong q) (f : X → ℝ) :
    m.integrate q (fun z => W.d q (s z.2)*f z.2) = m.ν.E f :=
  (m.right v q (fun x => W.d q (s x)*f x)).trans (h.transport hq f)

/-- The observable tilt has unit mean under physical play (sec:sieve). -/
theorem Typed.mean (h : m.Typed s) (v : m.Valid) (hq : Strong q) (V : X → X → D → D → Bool) :
    GapFormal.avg (m.physical V) (m.tilt s q) = 1 := by
  have he := m.average_tilt h v V q (fun _ _ => 1)
  have hl := h.left v hq (fun _ => 1)
  have hr := h.right v hq (fun _ => 1)
  simp only [mul_one,Draw.const] at he hl hr
  rw [he]
  unfold integrate W.mid
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib]
  unfold integrate at hl hr
  rw [hl,hr]
  norm_num

end Menu
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costrest.tex. Exact second moment of the role tilt before
forgetting the hidden role, then the bound for the actual sampler. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap)
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]
namespace Menu.Typed
variable {m : Menu X} {s : X → Style} (h : m.Typed s) (v : m.Valid) (q : Schedule)
include h

omit h in
/-- Evaluate the second moment of the average of two independent draws (sec:sieve). -/
private lemma mean_square (p : Draw X) (f : X → ℝ) :
    (p.product p).E (fun z => ((f z.1 + f z.2)/2)^2) =
      (p.E (fun x => f x ^ 2) + p.E f ^ 2)/2 := by
  have e (x y : ℝ) : ((x+y)/2)^2 = (1/4)*(x^2 + 2*x*y + y^2) := by ring
  simp only [Draw.product_E,e,Draw.scale,Draw.add,Draw.const,Draw.scale',sq]
  ring

/-- The second moment for two independent prompts reduces to the style moment (sec:sieve). -/
lemma independent_second : m.independent.E (fun z => W.mid q (s z.1) (s z.2)^2) =
    W.moment q := by
  rw [independent]
  have e := mean_square m.ν (fun x => W.d q (s x))
  rw [nu_E,nu_E] at e
  simp only [h.const _ (W.d q),h.const _ (fun i => W.d q i ^ 2)] at e
  exact e
include v

/-- Evaluate the second moment before averaging out the hidden roles (sec:sieve). -/
lemma exact_second :
    m.integrate (q^2) (fun z => W.mid q (s z.1) (s z.2)^2) = W.second q := by
  have hm : ScalePrice.Marginals (fair m.B) (m.side .full) (m.side .full) :=
    ⟨v.b,fun f => (fair_swap m.B (fun z => f z.1)).trans (v.b f)⟩
  rw [expand,h.joint_mid v.p,h.joint_mid v.j,h.joint_mid v.a,h.joint_mid v.c,
    h.joint hm (fun i j => W.mid q i j^2),h.joint_mid v.i,h.independent_second]
  simp only [W.second,Pi.pow_apply]
  ring
variable (V : X → X → D → D → Bool)

/-- The covariance budget is for this exact prompt pair (sec:sieve). -/
theorem centered [Fintype D] (hq : Strong q) :
    GapFormal.avg (m.physical V) (fun x y => (1-m.tilt s q x y)^2) ≤ W.second q - 1 := by
  let G := m.physical V
  have hn : G.total ≠ 0 := by unfold G physical; rw [m.total,W.total]; norm_num
  have he := m.average_sq h v V q
  rw [h.exact_second v q] at he
  have hm := h.mean v hq V
  have ec := center_sq G hn (m.tilt s q)
  rw [hm,one_pow] at ec
  simp_rw [show ∀ u : ℝ, (1-u)^2 = (u-1)^2 by intro u; ring]
  exact ec.trans_le (sub_le_sub he le_rfl)

end Menu.Typed
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costdirect.tex and costlindenprice.tex. Structural slot
laws from rational finite sampling of the six comparisons. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap Odds FiniteOdds)
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]
namespace Menu
variable (m : Menu X)

/-- Rationality can be checked independently on each draw (sec:direct). -/
structure Rational : Prop where
  side : ∀ s, FiniteOdds (m.side s)
  p : FiniteOdds m.P
  j : FiniteOdds m.J
  i : FiniteOdds m.I
  a : FiniteOdds m.A
  c : FiniteOdds m.C
  b : FiniteOdds m.B

/-- Check the required weights of the independent style distribution (sec:direct). -/
private lemma nu_odds (s : Style) : Odds (W.ν s) := by
  cases s
  · exact ⟨1682134671221854001515492,2976798748868558360968197,by decide,
      by norm_num [W.ν,W.L,W.ind,W.both,W.F,W.u]⟩
  · exact ⟨412835747447140170228626,2976798748868558360968197,by decide,
      by norm_num [W.ν,W.R,W.ind,W.both,W.F,W.u]⟩
  · exact ⟨821799,2774157,by decide,by norm_num [W.ν,W.ind,W.both,W.F]⟩
  · exact Odds.zero

/-- Check the sampling weights for all six tests and the independent branch (sec:direct). -/
private lemma odds_ledger : Odds W.P ∧ Odds W.J ∧ Odds W.I ∧ Odds W.A ∧
    Odds W.C ∧ Odds W.B ∧ Odds W.ind := by
  exact ⟨⟨51184428,100000000,by decide,by norm_num [W.P]⟩,
    ⟨23472891,100000000,by decide,by norm_num [W.J]⟩,
    ⟨2654744,100000000,by decide,by norm_num [W.I]⟩,
    ⟨3516256,100000000,by decide,by norm_num [W.A]⟩,
    ⟨14782859,100000000,by decide,by norm_num [W.C]⟩,
    ⟨1614665,100000000,by decide,by norm_num [W.B]⟩,
    ⟨2774157,100000000,by decide,by norm_num [W.ind,W.both,W.F]⟩⟩
variable {m} {V : X → X → D → D → Bool}

/-- The independent marginal on line, batch and full prompts has rational weights (sec:direct). -/
lemma Rational.nu (h : m.Rational) : FiniteOdds m.ν :=
  fun x => (((nu_odds .line).mul (h.side _ x)).add
    ((nu_odds .batch).mul (h.side _ x))).add ((nu_odds .full).mul (h.side _ x))

/-- Integer realization for the whole slot after summing all preimages (sec:direct). -/
theorem Rational.discrete (h : m.Rational) (V : X → X → D → D → Bool) :
    Discrete (m.physical V) := by
  obtain ⟨p,j,i,a,c,b,v⟩ := odds_ledger
  have f (z) : Odds (m.raw 1 z) := by
    simp only [raw,cut,Pi.one_apply,one_mul]
    exact (((((p.mul (h.p.oriented z)).add (j.mul (h.j.oriented z))).add
      (a.mul (h.a.oriented z))).add (c.mul (h.c.oriented z))).add
      (b.mul (h.b.oriented z))).add ((i.mul (h.i.oriented z)).add
        (v.mul (h.nu.product h.nu z)))
  obtain ⟨s,n,hs,e⟩ := Odds.clear f
  exact ⟨s,fun x y => n (x,y),hs,fun x y => e (x,y)⟩

end Menu
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costrest.tex and costreuse.tex. The observable density
at one uninspected coordinate gives the exact mean square at the independent
center. No role is adjoined to the argument of a player's measurement. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Menu
open ScalePrice (Style fair fair_E fair_swap)
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.Transfer Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder Kronecker
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {X D ι κ J : Type} [Fintype X] [Nonempty X] [Fintype D]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {m : Menu X} {V : X → X → D → D → Bool} {s : X → Style} {q : Schedule}
  {price : J → Penalty} {hq : 0 ≤ q} (S : Exposure (m.game V q hq) price ι κ)

/-- The independent midpoint is unconditional, across addresses and formats (sec:sieve). -/
def center := m.ν.center m.ν S.u S.v

/-- Mean squared variation of the two vector families around their common center (sec:sieve). -/
def spread := m.ν.variation m.ν S.u S.v (center S)

omit [Nonempty X] [Fintype D] in
/-- Recover the raw integral by restoring the game total (sec:sieve). -/
lemma avg_eq (f : X → X → ℝ) :
    m.integrate q (fun z => f z.1 z.2) =
      W.U q * GapFormal.avg (m.game V q hq) f := by
  rw [avg_game,mul_div_cancel₀ _ (W.U_pos hq).ne']

/-- The left density recovers the independent left second moment (sec:sieve). -/
lemma mass_left (h : m.Typed s) (v : m.Valid) (hp : Strong q) :
    m.integrate q (fun z => W.d q (s z.1)*N₂ (S.z z.1 z.2)) =
    m.ν.E (fun x => N₂ (S.u x)) := by
  rw [← h.left v hp (fun x => N₂ (S.u x))]
  rw [avg_eq (hq:=hq) (V:=V) (fun x y => W.d q (s x)*N₂ (S.z x y)),
    avg_eq (hq:=hq) (V:=V) (fun x _ => W.d q (s x)*N₂ (S.u x)),
    ← reaverage_right (m.game V q hq) (fun x y => W.d q (s x)*N₂ (S.z x y))]
  congr 2
  funext x y
  rw [S.norm_u,Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

/-- The right density recovers the independent right second moment (sec:sieve). -/
lemma mass_right (h : m.Typed s) (v : m.Valid) (hp : Strong q) :
    m.integrate q (fun z => W.d q (s z.2)*N₂ (S.z z.1 z.2)) =
    m.ν.E (fun y => N₂ (S.v y)) := by
  rw [← h.right v hp (fun y => N₂ (S.v y))]
  rw [avg_eq (hq:=hq) (V:=V) (fun x y => W.d q (s y)*N₂ (S.z x y)),
    avg_eq (hq:=hq) (V:=V) (fun _ y => W.d q (s y)*N₂ (S.v y)),
    ← reaverage_left (m.game V q hq) (fun x y => W.d q (s y)*N₂ (S.z x y))]
  congr 2
  funext x y
  rw [S.norm_v,Finset.mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm ..

/-- Express the weighted joint mass as center energy plus variation (sec:sieve). -/
theorem independent_mass (h : m.Typed s) (v : m.Valid) (hp : Strong q) :
    m.integrate q (fun z => W.mid q (s z.1) (s z.2)*N₂ (S.z z.1 z.2)) =
      N₂ (center S) + spread S := by
  have hl := mass_left S h v hp
  have hr := mass_right S h v hp
  rw [spread,center,Draw.center_eq]
  unfold integrate at *
  simp only [W.mid,div_mul_eq_mul_div,← mul_div_assoc,add_mul,mul_add,← sum_div,
    sum_add_distrib,hl,hr]

end MIPStar.GapFormal.HalfGap.Menu
end

/-! Dinur/paper/costrest.tex sec:sieve. Rewrite the signed price as the
shifted mean square minus the actual losses on the five active tests. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Menu
open ScalePrice (Style fair fair_E fair_swap)
open Signal Connes.Dinur Connes.Dinur.Transfer Finset
set_option maxHeartbeats 1100000
variable {X D : Type} [Fintype X] [Fintype D] (m : Menu X)
  (V : X → X → D → D → Bool) (s : X → Style) {q : Schedule} (r : Rates) (p : Price)

/-- Active losses have unnormalized role weights (sec:sieve). -/
def activeLoss (q : Schedule) (f : X → X → ℝ) := ∑ z : X × X, m.cut q z * f z.1 z.2

/-- Expand the active rejection mass into the five measured role losses (sec:sieve). -/
theorem activeLoss_eq (q : Schedule) (f : X → X → ℝ) :
    let l := fun z : X × X => f z.1 z.2
    m.activeLoss q f =
      q .common*W.P*(fair m.P).E l + q .common*W.J*(fair m.J).E l +
        q .left*W.A*(fair m.A).E l +
        q .common*W.C*(fair m.C).E l + q .right*W.B*(fair m.B).E l := by
  simp only [activeLoss,cut,Draw.E,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]
variable (t : Sieve.Pattern) (h : m.Typed s) (v : m.Valid)
include h v
local notation "q₀" => rate t
local notation "b₀" => classify s

omit [Fintype D] in
lemma price_at (hp : Strong q₀) (z : X × X) (u w : D) :
    m.raw q₀ z * due (m.physical V) m.active b₀ t r p (m.tilt s q₀) z.1 z.2 u w =
      r.gap*(m.raw q₀ z*W.mid q₀ (s z.1) (s z.2)) -
        p.h*m.cut (q₀*fee t) z*(if V z.1 z.2 u w then 0 else 1) := by
  have e : m.probSkip s q₀ z ≠ 0 :=
    (ScalePrice.Coin.skip_pos (hp _) (m.active.bounds z.1 z.2)).ne'
  rw [← m.after_skip h v q₀ z,due,mul_assoc]
  change m.raw 1 z * (m.probSkip s q₀ z * ((_ -
    p.h*((if V z.1 z.2 u w then 0 else m.active.prob z.1 z.2)*q₀ (b₀ z.1 z.2)*
    fee t (b₀ z.1 z.2)))/m.probSkip s q₀ z)) = _
  rw [mul_div_cancel₀ _ e,← h.balance v,← m.activated z,Pi.mul_apply]
  unfold tilt
  split <;> ring

theorem price_eq (hq : 0 ≤ q₀) (hp : Strong q₀) (f : X → X → D → D → ℝ) :
    W.U q₀ * GapFormal.avg (m.game V q₀ hq) (fun x y => ∑ u, ∑ w,
      due (m.physical V) m.active b₀ t r p (m.tilt s q₀) x y u w*f x y u w) =
    r.gap*m.integrate q₀ (fun z => W.mid q₀ (s z.1) (s z.2)*∑ u, ∑ w, f z.1 z.2 u w) -
      p.h*m.activeLoss (q₀ * fee t)
        (fun x y => ∑ u, ∑ w, if V x y u w then 0 else f x y u w) := by
  rw [← avg_eq]
  unfold integrate activeLoss
  simp only [Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  dsimp only
  rw [← mul_assoc,m.price_at V s r p t h v hp]
  split <;> ring

end MIPStar.GapFormal.HalfGap.Menu
end
