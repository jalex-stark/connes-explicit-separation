import Connes.HalfGap.Base
import Connes.HalfGap.Game.Transfer
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples

/-! costlindenprice.tex. Per-message rounding and the final comparison. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur

/-- Four separate fixed-width encodings at the HalfGap caps. -/
theorem linden_caps (C : CGame) (x : C.nX ≤ 2^1424048) (y : C.nY ≤ 2^1424048)
    (a : C.nA ≤ 2^841480) (b : C.nB ≤ 2^841480) :
    messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  obtain ⟨m,n⟩ := message_caps C x y a b
  obtain ⟨p,q⟩ := HalfGapRun.bits
  constructor <;> omega

namespace HalfGap

/-- Uncapped success and retained mass suffice after conditioning. -/
theorem ratio {s p g : ℝ} (hp : p ≤ 4965836489/9944987188)
    (hg : 998665229/1000000000 ≤ g) (hs : g*s ≤ p) : s < 499999/1000000 := by
  by_contra! h
  have n := mul_le_mul hg h (by norm_num) (by linarith only [hg])
  linarith only [hp,n,hs]

end HalfGap
end MIPStar.GapFormal
end

/-! sec:sieve. Three distinguished classes of active failures. The count is formed
before choosing either inspection row. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Connes.Dinur Sieve ScalePrice
set_option maxHeartbeats 800000

inductive Band where
  | common
  | left
  | right
  deriving DecidableEq, Fintype

def mark : Band → Count
  | .common => (1,0,0)
  | .left => (0,1,0)
  | .right => (0,0,1)

def rate (r : Pattern) (k : Band) : ℝ := r.prob (mark k)

def fee (r : Pattern) (k : Band) : ℝ := r.loss (mark k)
variable (r : Pattern) {n : ℕ}

lemma rates (k : Band) :
    rate r k = ((match k with
      | .common => r.q
      | .left => r.a
      | .right => r.b : ℕ) : ℝ)/den := by
  cases k <;> simp [rate,mark,Pattern.prob,Pattern.prod,Connes.Dinur.Sieve.total]

lemma fees (k : Band) :
    fee r k = ((match k with
      | .common => den
      | .left => r.u
      | .right => r.v : ℕ) : ℝ)/den := by
  cases k <;> simp [fee,mark,Pattern.loss,Pattern.units]

def Positive := 0 < r.q ∧ 0 < r.a ∧ 0 < r.b

lemma rate_range (h : r.Fit) (e : Positive r) (k : Band) : rate r k ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨?_, Pattern.max_one h _⟩
  rw [rates]
  obtain ⟨i,j,m⟩ := e
  have hden : 0 < den := by decide
  cases k <;> simp only <;> positivity

lemma prob_zero : r.prob 0 = 1 := by
  simp [Pattern.prob,Pattern.prod,Connes.Dinur.Sieve.total]

lemma prob_add (i j : Count) : r.prob (i+j) = r.prob i*r.prob j := by
  have e : Connes.Dinur.Sieve.total (i+j) = Connes.Dinur.Sieve.total i + Connes.Dinur.Sieve.total j := by simp only [Connes.Dinur.Sieve.total,Prod.fst_add,Prod.snd_add]; ring
  simp only [Pattern.prob,Pattern.prod,e,Prod.fst_add,Prod.snd_add,pow_add,Nat.cast_mul]
  ring

lemma loss_zero : r.loss 0 = 0 := by
  simp [Pattern.loss,Pattern.units]

lemma loss_add (i j : Count) : r.loss (i+j) = r.loss i + r.loss j := by
  simp only [Pattern.loss,Pattern.units,Prod.fst_add,Prod.snd_add,Nat.cast_add,Nat.cast_mul]
  ring

def counts (k : Fin n → Band) (b : Mask n) : Count :=
  ∑ i, if b i then mark (k i) else 0

lemma prob_counts (k : Fin n → Band) (b : Mask n) :
    r.prob (counts k b) = ∏ i, if b i then rate r (k i) else 1 := by
  unfold counts
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [prob_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,prob_add,ih]
    cases b i <;> simp [rate,prob_zero]

lemma loss_counts (k : Fin n → Band) (b : Mask n) :
    r.loss (counts k b) = ∑ i, if b i then fee r (k i) else 0 := by
  unfold counts
  generalize (univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [loss_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,loss_add,ih]
    cases b i <;> simp [fee,loss_zero]

end MIPStar.GapFormal.HalfGap
end

/-! sec:sieve. The same three-color failure experiment gives the tilted probability and
the weighted loss with independently chosen prices at one marked slot. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Connes.Dinur Sieve ScalePrice Coin
set_option maxHeartbeats 800000
variable {n : ℕ} (r : Pattern) (k : Fin n → Band) (a : Fin n → ℝ) (V : Fin n → Bool)

def thinned (i : Fin n) := (1-rate r (k i))*a i

def biased (i : Fin n) (b : Bool) :=
  failure a V i b * if b then rate r (k i) else 1

lemma bias (b : Mask n) :
    mass (failure a V) b * r.prob (counts k b) = mass (biased r k a V) b := by
  rw [prob_counts,mass,← prod_mul_distrib]
  rfl

lemma pair_sum (i : Fin n) :
    biased r k a V i false + biased r k a V i true =
      single (thinned r k a) V 0 i := by
  cases e : V i <;> simp [biased,Coin.failure,bad,single,skip,thinned,e]
  ring

theorem pass_color :
    (∑ b, mass (failure a V) b * r.prob (counts k b)) =
    ScalePrice.Coin.pass (thinned r k a) V 0 := by
  simp_rw [bias]
  exact sum_mass _ (pair_sum r k a V)

def lossTerm (i : Fin n) := bad a V i * rate r (k i) * fee r (k i)

def bill := ∑ i, lossTerm r k a V i * rest (single (thinned r k a) V 0) i

theorem loss_color :
    (∑ b, mass (failure a V) b * (r.prob (counts k b) * r.loss (counts k b))) =
    bill r k a V := by
  simp_rw [← mul_assoc,bias,loss_counts, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have t := Coin.mark _ (pair_sum r k a V) i (fun b => if b then fee r (k i) else 0)
  simpa only [Bool.false_eq_true,if_false,if_true,mul_zero,zero_add,biased,Coin.failure,
    lossTerm] using t

end MIPStar.GapFormal.HalfGap
end

/-! sec:sieve. Failure count law for arbitrary finite play. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Connes.Dinur Sieve Finset ScalePrice
set_option maxHeartbeats 1000000

def support (n : ℕ) : Finset Count :=
  insert 0 (univ.image (fun z : (Fin n → Band) × Mask n => counts z.1 z.2))
variable {n : ℕ} {X Y A B ι κ : Type}

lemma count_mem (k : Fin n → Band) (b : Mask n) : counts k b ∈ support n :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ (k,b)))

def classes (k : X → Y → Band) (z : Sample n X Y) (i : Fin n) :=
  k (z i).1 (z i).2
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (G : Game X Y A B) (a : Active X Y)
  (k : X → Y → Band) (S : GapFormal.Play n X Y A B ι κ)

/-- Failure count law shared by both rows (sec:sieve). -/
def tally (j : Count) := playMean G S fun z u v =>
  ∑ b : Mask n, if counts (classes k z) b = j then
    Coin.mass (Coin.failure (a.word z) (checks G z u v)) b
    else 0

/-- Group all active-failure masks by their failure counts (sec:sieve). -/
theorem group_tally (f : Count → ℝ) :
    (∑ j ∈ support n, tally G a k S j * f j) =
    playMean G S (fun z u v => ∑ b : Mask n,
      Coin.mass (Coin.failure (a.word z) (checks G z u v)) b * f (counts (classes k z) b)) := by
  simp only [tally,playMean_scale]
  rw [playMean_sum]
  congr 1
  funext z u v
  simp only [Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by
    simp only [sum_ite_eq,count_mem,if_true]

/-- The actual joint play gives a normalized count law supported through n (sec:sieve). -/
theorem tally_law (ht : G.total ≠ 0) : Sieve.Law (support n) (tally G a k S) := by
  refine ⟨mem_insert_self ..,fun _ _ => playMean_nonneg _ _ fun z u v => sum_nonneg fun b _ =>
    ?_,?_⟩
  · split
    · exact Coin.nonnegative _ _ (a.word_bounds z) b
    · exact le_rfl
  · simpa only [mul_one,Coin.normalize,playMean_one G S ht] using
       group_tally G a k S (fun _ => 1)

/-- Winning every comparison implies zero active failures (sec:sieve). -/
theorem win_tally : (G.pow n).winProb S.corr ≤ tally G a k S 0 := by
  rw [← survive_all]
  refine expect_mono G fun z => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  have hn := S.corr_isProb.nonneg (fun i => (z i).1) (fun i => (z i).2) u v
  have h (b : Mask n) := Coin.nonnegative _ (checks G z u v) (a.word_bounds z) b
  split
  · rename_i hV
    have he : Coin.mass (Coin.failure (a.word z) (checks G z u v)) (fun _ => false) = 1 := by
      simp [Coin.mass,Coin.failure,Coin.bad,checks,fun i => hV i (mem_univ i)]
    apply le_mul_of_one_le_right hn
    apply le_trans _ (single_le_sum _ (mem_univ (fun _ : Fin n => false)))
    · simp [he,counts]
    · intro b _
      split
      · exact h b
      · exact le_rfl
  · exact mul_nonneg hn (sum_nonneg fun b _ => by split; exact h b; exact le_rfl)

end MIPStar.GapFormal.HalfGap
end

/-! sec:sieve. Integrating the three inspection probabilities into the posterior
of being inspected lets us reuse the single-mask entropy theorem at skip parameter zero. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Connes.Dinur Sieve Finset ScalePrice
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B ι κ : Type} (a : Active X Y)
  (k : X → Y → Band) (r : Pattern) (hr : r.Fit)

def thin : Active X Y where
  prob x y := (1-rate r (k x y))*a.prob x y
  bounds x y := by
    have v : 0 ≤ rate r (k x y) := r.nonneg _
    have w : rate r (k x y) ≤ 1 := Pattern.max_one hr _
    have e := a.bounds x y
    exact ⟨mul_nonneg (sub_nonneg.mpr w) e.1,
      (mul_le_of_le_one_left e.1 (by linarith only [v])).trans e.2⟩

lemma skipped (hr : r.Fit) (x : X) (y : Y) :
    Coin.skip 0 ((thin a k r hr).prob x y) =
      Coin.skip (rate r (k x y)) (a.prob x y) := by
  simp only [thin,Coin.skip]
  ring
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] (G : Game X Y A B) (S : GapFormal.Play n X Y A B ι κ)

def losses := playMean G S fun z u v =>
  bill r (classes k z) (a.word z) (checks G z u v)

lemma tally_pass (c : Sieve.Row) (hc : c.base.Fit) :
    c.pass (support n) (tally G a k S) = passed G (thin a k c.base hc) S 0 := by
  rw [Sieve.Row.pass,group_tally G a k S c.base.prob]
  simp_rw [pass_color]
  rfl

lemma tally_loss (c : Sieve.Row) :
    c.loss (support n) (tally G a k S) = losses a k c.base G S := by
  simp only [Sieve.Row.loss,mul_assoc]
  rw [group_tally G a k S (fun j => c.base.prob j * c.base.loss j)]
  simp_rw [loss_color]
  rfl

end MIPStar.GapFormal.HalfGap
end

/-! sec:sieve. Charge the weighted failures to the loss on the actual remaining slots. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Connes.Dinur Sieve Finset ScalePrice Transfer
set_option maxHeartbeats 900000

private lemma fund {n : ℕ} (r : Pattern) (k : Fin n → Band)
    (a : Fin n → ℝ) (V : Fin n → Bool) (b : Fin n → ℝ)
    (h : ∀ i, b i ∈ Set.Icc (0:ℝ) 1) (he : b = thinned r k a)
    (w m : Fin n → ℝ) (t : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hk : ∀ i, Coin.skip 0 (b i)*m i = w i - t*lossTerm r k a V i) :
    Coin.pass b V 0 * (∑ i, w i) - t*bill r k a V ≤
      ∑ j, Coin.mass (Coin.kept b V 0) j * ∑ i ∈ (Coin.inspected j)ᶜ, m i := by
  subst b
  rw [Coin.marked_sum,bill,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [hk,sub_mul,mul_assoc t,mul_comm (Coin.pass _ _ _)]
  exact sub_le_sub (mul_le_mul_of_nonneg_left
    (Coin.drop_one _ V h ⟨le_rfl,zero_le_one⟩ i) (hw i)) le_rfl
variable {n : ℕ} {X Y A B ι κ : Type}
  (G : Game X Y A B) (a : Active X Y) (k : X → Y → Band)
  (r : Pattern) (e : Rates) (p : Price) (w : X → Y → ℝ)

def due (x : X) (y : Y) (u : A) (v : B) :=
  (e.gap*w x y - p.h*((if G.V x y u v then 0 else a.prob x y)*rate r (k x y)*fee r (k x y))) /
    Coin.skip (rate r (k x y)) (a.prob x y)
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (S : GapFormal.Play n X Y A B ι κ)

theorem charged (hr : r.Fit) (h : Positive r) (hw : ∀ x y, 0 ≤ w x y) :
    e.gap*weighted G (thin a k r hr) S w 0 - p.h*losses a k r G S ≤
      ∑ b, payment G (thin a k r hr) S 0 (due G a k r e p w) b := by
  simp_rw [payment_eq]
  rw [playMean_sum,weighted_eq,losses,← mean_scale,← mean_scale G S p.h,← mean_sub]
  apply mean_mono
  intro z u v
  rw [mul_left_comm,Finset.mul_sum]
  refine fund r (classes k z) (a.word z) (checks G z u v) _
    ((thin a k r hr).word_bounds z) rfl
    (fun i => e.gap*w (z i).1 (z i).2)
    (fun i => due G a k r e p w (z i).1 (z i).2 (u i) (v i)) p.h
    (fun _ => mul_nonneg e.gd (hw _ _)) ?_
  intro i
  unfold due Active.word
  rw [skipped]
  exact mul_div_cancel₀ _ (Coin.skip_pos (rate_range r hr h _).1 (a.word_bounds z i)).ne'

end MIPStar.GapFormal.HalfGap
end

/-! sec:sieve. Stack all uninspected indices and derive the row test. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Connes.Dinur.Transfer Real
variable {G : Game X Y A B} {a : Active X Y} {k : X → Y → Band}
  {c : Sieve.Row} {r : Rates} {p : Price}

section
variable [Nonempty X] [Nonempty Y]

/-- A law for a remaining (skipped) position, its tilt and the local price (sec:sieve). -/
structure Inspection (G : Game X Y A B) (a : Active X Y)
    (k : X → Y → Band) (c : Sieve.Row)
    (r : Rates) (p : Price) where
  H : Game X Y A B
  U : ℝ
  w : X → Y → ℝ
  fit : c.base.Fit
  skip : SkipLaw G H (thin a k c.base fit) 0 U
  positive : ∀ x y, 0 ≤ w x y
  normalized : GapFormal.avg G w = 1
  variance : GapFormal.avg G (fun x y => (1-w x y)^2) ≤ r.var
  cost : UnitCost H (due G a k c.base r p w) p.t
end

private lemma bounds (S : GapFormal.Play n X Y A B ι κ) (ht : G.total ≠ 0)
    (hf : c.base.Fit) (h : 0.49 ≤ tally G a k S 0) :
    passed G (thin a k c.base hf) S 0 ∈ Set.Ioc (0:ℝ) 1 := by
  have d := tally_law G a k S ht
  constructor
  · rw [← tally_pass a k G S c hf]
    have h₀ : tally G a k S 0 * c.base.prob 0 ≤ c.pass (support n) (tally G a k S) :=
      single_le_sum (f:=fun f => tally G a k S f*c.base.prob f)
        (fun f hm => mul_nonneg (d.pos f hm) (c.base.nonneg _)) d.mem
    rw [prob_zero,mul_one] at h₀
    linarith only [h,h₀]
  · exact le_trans (mean_mono G S (g:=fun _ _ _ => 1) fun z u v =>
      (Coin.pass_bounds _ _ _ ((thin a k c.base hf).word_bounds z)
        ⟨le_rfl,zero_le_one⟩).2) (playMean_one G S ht).le

/-- Divide the whole cost estimate by the same positive normalizer (sec:sieve). -/
private lemma divide {t v k s d m : ℝ} (hm : 0 < m)
    (h : t*v-k*s ≤ d) : t*(v/m) ≤ k*(s/m)+d/m := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hm.le

/-- Derive the direct count test for the given strategy when its zero-failure mass is at least
0.49 (sec:sieve). -/
theorem Inspection.test [Nonempty X] [Nonempty Y]
    (d : Inspection G a k c r p) (ht : G.total ≠ 0) (hc : Comparison G) (hn : 0 < n)
    (hq : Positive c.base) (hp : 0 ≤ p.t)
    (S : GapFormal.Play n X Y A B ι κ) (h : 0.49 ≤ tally G a k S 0) :
    c.Test n (support n) (tally G a k S) r p := by

  have hq' : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  obtain ⟨hl,hh⟩ := bounds S ht (c:=c) d.fit h
  have e := (charged G a k c.base r p d.w S d.fit hq d.positive).trans
    (d.cost.all S d.skip ht hc hq' hp hl)
  have h₁ : 0 < (n:ℝ) := by positivity
  rw [Sieve.Row.Test,tally_pass a k G S c d.fit,tally_loss]
  let b := thin a k c.base d.fit
  refine ⟨⟨weighted G b S d.w 0/n,
    2*(-passed G b S 0*log (passed G b S 0))/n,
    div_nonneg (weighted_nn G b S d.w hq' d.positive) h₁.le,
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.le) (log_nonpos hl.le hh))) h₁.le,
    ?_,paid_covariance G b S d.w ht hn hq' d.normalized d.variance,
    (mul_div_cancel₀ _ h₁.ne').le⟩⟩
  rw [sub_sub_cancel,← mul_div_assoc p.t]
  exact divide h₁ e

end MIPStar.GapFormal.HalfGap
end
