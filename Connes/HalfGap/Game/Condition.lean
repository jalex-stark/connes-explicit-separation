import Connes.HalfGap.Base
import Connes.HalfGap.Game.Binary
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Marginal
import Connes.HalfGap.Game.Mask
import Connes.HalfGap.Game.Tails
import Connes.HalfGap.Game.Transfer
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.FlagBounds
import Connes.HalfGap.Lemmas.Samples

/-! sec:jet. Condition a verifier on an arbitrary pair of local predicates, and
recover the restricted expectation before taking a supremum. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Signal
open scoped Classical
set_option maxHeartbeats 800000
variable {X Y A B C D : Type} [Fintype X] [Fintype Y]
  (G : Game X Y A B) (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q]
  (f : X → C → A) (g : Y → D → B)

def restrict : Game (Subtype p) (Subtype q) C D where
  w x y := G.w x.val y.val
  w_nonneg _ _ := G.w_nonneg _ _
  V x y u v := G.V x.val y.val (f x.val u) (g y.val v)

def joint : ℝ := GapFormal.avg G (fun x y => if p x ∧ q y then 1 else 0)

omit [Fintype X] [Fintype Y] [DecidablePred p] [DecidablePred q] in
theorem integral (h : Discrete G) : Discrete (restrict G p q f g) := by
  obtain ⟨c,w,hc,e⟩ := h
  exact ⟨c,fun x y => w x.val y.val,hc,fun _ _ => e _ _⟩

lemma sum_keep {Z : Type} [Fintype Z] (a : Z → Prop) [DecidablePred a] (v : Z → ℝ) :
    ∑ z, (if a z then v z else 0) = ∑ z : Subtype a, v z.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype a]
  simp [Subtype.property]
  exact sum_eq_zero fun z _ => if_neg z.property

lemma avg_keep (v : X → Y → ℝ) :
    avg G (fun x y => if p x ∧ q y then v x y else 0) =
    ∑ x : Subtype p, ∑ y : Subtype q, G.μ x.val y.val * v x.val y.val := by
  simp only [avg,mul_ite,mul_zero]
  rw [← sum_keep p (fun x => ∑ y : Subtype q, G.μ x y.val * v x y.val)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : p x
  · simp only [h,true_and, if_true]
    exact sum_keep q (fun y => G.μ x y * v x y)
  · simp [h]

lemma joint_eq : joint G p q = (restrict G p q f g).total / G.total := by
  rw [joint,avg_keep]
  simp only [Game.μ,mul_one,← Finset.sum_div,Game.total,restrict]

lemma joint_ne (h : 0 < joint G p q) : (restrict G p q f g).total ≠ 0 := by
  rw [joint_eq G p q f g] at h
  intro z
  simp [z] at h

lemma rescale (h : 0 < joint G p q) (v : X → Y → ℝ) :
    joint G p q * avg (restrict G p q f g) (fun x y => v x.val y.val) =
      avg G (fun x y => if p x ∧ q y then v x y else 0) := by
  have ht := joint_ne G p q f g h
  rw [joint_eq G p q f g,avg_keep]
  simp only [avg,Finset.mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← mul_assoc, Game.μ, Game.μ, div_mul_div_comm, mul_comm G.total _,
    mul_div_mul_left _ _ ht]
  rfl

end MIPStar.GapFormal.HalfGap
end

/-! sec:jet. The marginal sum law agrees with the corresponding cost in the powered game. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Binary
set_option maxHeartbeats 800000
variable {X Y A B : Type} [Fintype X] [Fintype Y]

theorem sums {Z : Type} [Fintype Z] (w : Z → ℝ) (u : Z → ℕ) (W : Weights)
    (hw : ∀ f, ∑ z, w z * f (u z) = W f) (n : ℕ) (f : ℕ → ℝ) :
    ∑ z : Fin n → Z, (∏ i, w (z i))*f (∑ i, u (z i)) = repeatLaw W n f := by
  induction n generalizing f with
  | zero => simp [repeatLaw]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Z)).sum_comp,Fintype.sum_prod_type,
      repeatLaw,conv,← hw]
    refine sum_congr rfl fun z _ => ?_
    rw [← ih,Finset.mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp [Fin.consEquiv,Fin.prod_univ_succ,Fin.sum_univ_succ,mul_assoc]

theorem cost_law [Fintype A] [Fintype B] (G : Game X Y A B) (u : X → Y → ℕ) (W : Weights)
    (hw : ∀ f, GapFormal.avg G (fun x y => f (u x y)) = W f) (n : ℕ) (f : ℕ → ℝ) :
    GapFormal.avg (G.pow n) (fun x y => f (∑ i, u (x i) (y i))) = repeatLaw W n f := by
  have e := expect_split G (n:=n) (fun z => f (∑ i, u (z i).1 (z i).2))
  rw [← show expect G (n:=n) (fun z => f (∑ i, u (z i).1 (z i).2)) =
    GapFormal.avg (G.pow n) (fun x y => f (∑ i, u (x i) (y i))) from e]
  refine sums (fun z : X × Y => G.μ z.1 z.2) (fun z => u z.1 z.2) W ?_ n f
  intro k
  rw [Fintype.sum_prod_type]
  exact hw k

def fits {n : ℕ} (t a : X → ℕ) (q b : ℕ) (x : Fin n → X) :=
  (∑ i, t (x i)) ≤ q ∧ (∑ i, a (x i)) ≤ b

def totalFit {n : ℕ} (t a : X → ℕ) (q b : ℕ) (x : Fin n → X) :=
  fit q (∑ i, t (x i)) + fit b (∑ i, a (x i))

omit [Fintype X] in
theorem fit_ineq {n : ℕ} (t a : X → ℕ) (q b : ℕ) (x : Fin n → X)
    [Decidable (fits t a q b x)] :
    totalFit t a q b x ≤ 1 + (if fits t a q b x then 1 else 0) := by
  unfold totalFit fit fits
  split_ifs <;> norm_num
  all_goals tauto

end MIPStar.GapFormal.HalfGap
end

/-! Bound joint overflow using the four one-sided costs. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Binary Connes.Dinur
open scoped Classical
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X] {G : Game X X D D} {t a : X → ℕ}

structure Marginals (G : Game X X D D) (t a : X → ℕ) : Prop where
  ql : ∀ f, GapFormal.avg G (fun x _ => f (t x)) = Q f
  qr : ∀ f, GapFormal.avg G (fun _ y => f (t y)) = Q f
  al : ∀ f, GapFormal.avg G (fun x _ => f (a x)) = A f
  ar : ∀ f, GapFormal.avg G (fun _ y => f (a y)) = A f

abbrev inside (t a : X → ℕ) (x : Fin 2843 → X) := fits t a (4*1424048) 841480 x

theorem retained [Fintype D] (m : Marginals G t a) (h : G.total ≠ 0) :
    998665229/1000000000 ≤ joint (G.pow 2843) (inside t a) (inside t a) := by
  apply HalfGapRun.fit q_tail a_tail
  have ne : (G.pow 2843).total ≠ 0 := by rw [Game.total_pow]; exact pow_ne_zero _ h
  have w (x y : Fin 2843 → X) :
      totalFit t a (4*1424048) 841480 x + totalFit t a (4*1424048) 841480 y ≤
      3+(if inside t a x ∧ inside t a y then 1 else 0) := by
    have l := fit_ineq t a (4*1424048) 841480 x
    have r := fit_ineq t a (4*1424048) 841480 y
    unfold inside
    by_cases ex : fits t a (4*1424048) 841480 x <;>
      by_cases ey : fits t a (4*1424048) 841480 y <;>
      simp only [ex,ey,true_and,false_and,if_true,if_false] at l r ⊢ <;> linarith only [l,r]
  have e := avg_mono (G.pow 2843) w
  simp only [totalFit,avg_add,avg_const _ ne] at e
  rw [cost_law G (fun x _ => t x) Q m.ql,cost_law G (fun x _ => a x) A m.al,
    cost_law G (fun _ y => t y) Q m.qr,cost_law G (fun _ y => a y) A m.ar] at e
  unfold joint
  linarith only [e]

end MIPStar.GapFormal.HalfGap
end

/-! sec:jet. Quarter-bit Kraft bound, including the restriction on replies. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Real
open scoped Classical
set_option maxHeartbeats 800000
variable {X : Type} [Fintype X]

def z : ℝ := √(√((2:ℝ)⁻¹))

lemma z4 : z^4 = (2:ℝ)⁻¹ := by
  unfold z
  rw [show 4 = 2*2 by decide,pow_mul,sq_sqrt (by positivity),sq_sqrt (by norm_num)]

lemma zpos : 0 ≤ z := sqrt_nonneg _

lemma zbound : z ≤ 840897/1000000 := by
  apply le_of_not_gt
  intro h
  have u := pow_le_pow_left₀ (by norm_num) h.le 4
  rw [z4] at u
  norm_num at u

lemma zone : z ≤ 1 := zbound.trans (by norm_num)

lemma headers : z^2 + z^14 + z^12 + 16*z^31 < 1 := by
  have k (n : ℕ) := pow_le_pow_left₀ zpos zbound n
  exact lt_of_le_of_lt (add_le_add (add_le_add (add_le_add (k 2) (k 14)) (k 12))
    (mul_le_mul_of_nonneg_left (k 31) (by norm_num))) (by norm_num)

theorem kraft {w a : X → ℕ} (h : ∑ x, z^(w x) ≤ 1) (n q b : ℕ) :
    Fintype.card {x : Fin n → X // fits w a (4*q) b x} ≤ 2^q := by
  let f (x : Fin n → X) := z ^ (∑ k, w (x k))
  have hf (x) : 0 ≤ f x := pow_nonneg zpos _
  let p (x : Fin n → X) := fits w a (4*q) b x
  have total : (∑ x, f x) ≤ 1 := by
    have t := pow_le_pow_left₀ (show 0 ≤ ∑ x, z^(w x) from
      sum_nonneg fun _ _ => pow_nonneg zpos _) h n
    simpa only [Fintype.sum_pow, prod_pow_eq_pow_sum, one_pow, f] using t
  have bound : (∑ x : {x // p x}, f x.1) ≤ 1 := by
    rw [← Fintype.sum_subtype_add_sum_subtype p f] at total
    exact (le_add_of_nonneg_right (sum_nonneg fun _ _ => hf _)).trans total
  have e : (Fintype.card {x // p x} : ℝ) ≤ 2^q := by
    calc
      _ = ∑ _ : {x // p x}, (1:ℝ) := by simp
      _ ≤ ∑ x : {x // p x}, (2:ℝ)^q * f x.1 := by
        apply sum_le_sum
        intro x _
        have m : z^(4*q) ≤ f x.val := pow_le_pow_of_le_one zpos zone x.property.1
        rw [pow_mul,z4,inv_pow] at m
        rw [← mul_inv_cancel₀ (by positivity : (2:ℝ)^q ≠ 0)]
        exact mul_le_mul_of_nonneg_left m (by positivity)
      _ ≤ 2^q := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) bound
  exact_mod_cast e

end MIPStar.GapFormal.HalfGap
end

/-! sec:jet. Simulate conditional finite play by total extensions of the two local maps. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Finset Signal Connes.Dinur.BridgeJoin
open scoped Classical
set_option maxHeartbeats 800000
variable {X Y A B C D : Type} [Fintype X] [Fintype Y]
  (G : Game X Y A B) (p : X → Prop) (q : Y → Prop) [DecidablePred p] [DecidablePred q]
  (f : X → C → A) (g : Y → D → B)
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

theorem restricted (h : 0 < joint G p q) :
    joint G p q * (restrict G p q f g).qValue ≤ G.qValue := by
  have ht := joint_ne G p q f g h
  rcases isEmpty_or_nonempty (Subtype p) with hh|hh
  · exact (ht (by simp [Game.total])).elim
  rcases isEmpty_or_nonempty (Subtype q) with kk|kk
  · exact (ht (by simp [Game.total])).elim
  let a (x : X) : Subtype p := if r : p x then ⟨x,r⟩ else Classical.choice hh
  let b (y : Y) : Subtype q := if r : q y then ⟨y,r⟩ else Classical.choice kk
  rw [mul_comm, ← le_div_iff₀ h]
  apply Game.qValue_le _ (div_nonneg G.qValue_nonneg h.le)
  intro ι κ _ _ _ _ S
  rw [le_div_iff₀ h,mul_comm]
  let T := simulate S a b f g
  refine le_trans ?_ (G.le_qValue T)
  let v (x : X) (y : Y) := mass (T.corr x y) (G.V x y)
  have e : (restrict G p q f g).winProb S.corr =
      GapFormal.avg (restrict G p q f g) (fun x y => v x.val y.val) := by
    change GapFormal.avg _ (fun x y => mass (S.corr x y) ((restrict G p q f g).V x y)) = _
    apply congrArg (GapFormal.avg (restrict G p q f g))
    funext x y
    unfold v T
    rw [simulate_mass]
    simp only [a,b,dif_pos x.property,dif_pos y.property]
    rfl
  rw [e,rescale G p q f g h]
  change _ ≤ GapFormal.avg G v
  apply avg_mono
  intro x y
  split
  · exact le_rfl
  · exact (event_bounds T.corr_isProb x y _).1

end MIPStar.GapFormal.HalfGap
end

/-! An actual conditioned verifier and its question and answer counts. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Signal Finset
open scoped Classical
set_option maxHeartbeats 1000000
variable {X D I : Type} [Fintype X] {d : WidthLaw I}
  (G : Game X X D D) (c : Codec d X D)

abbrev cost (x : X) : ℕ := d.ask (c.kind x)

abbrev bits (x : X) : ℕ := d.reply (c.kind x)

abbrev admissible := inside (cost c) (bits c)

abbrev payload (x : Fin 2843 → X) (u : Fin (2^841480)) := c.read x u

def game := restrict (G.pow 2843) (admissible c) (admissible c) (payload c) (payload c)

structure Slot (G : Game X X D D) (c : Codec d X D) : Prop where
  nz : G.total ≠ 0
  finite : Discrete G
  mirror : Mirrors G.V
  visible : Visible G c c
  law : Marginals G (cost c) (bits c)
  length : ∑ x, z^(cost c x) ≤ 1

theorem parcel (s : Slot G c) {n b : ℕ} (p : (Fin n → X) → Prop)
    (hlen : ∀ x, p x → c.len x ≤ b) :
    Mirrors (restrict (G.pow n) p p (c.read (a:=b)) (c.read (a:=b))).V := by
  obtain ⟨Z,B,_,R,l,r,f,g,win⟩ := s.mirror
  refine ⟨_,_,inferInstance,R.pow n,fun p i => l (p.val i),fun p i => r (p.val i),
    fun p u => c.write b p.val (fun i => f (p.val i) (u i)),
    fun p v => c.write b p.val (fun i => g (p.val i) (v i)),?_⟩
  intro x y u v hp
  change (G.pow n).V x.val y.val
    (c.read x.val (c.write b x.val (fun i => f (x.val i) (u i))))
    (c.read y.val (c.write b y.val (fun i => g (y.val i) (v i)))) = true
  rw [c.read_write _ (hlen x.val x.property),c.read_write _ (hlen y.val y.property)]
  exact decide_eq_true (fun i => s.visible _ _ _ _ (win _ _ _ _ (R.proj hp i)))
variable [Fintype D]

theorem pack (s : Slot G c) (h : (G.pow 2843).qValue ≤ 4965836489/9944987188) :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499999/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^1424048 ∧ C.nY ≤ 2^1424048 ∧ C.nA ≤ 2^841480 ∧ C.nB ≤ 2^841480 ∧
      messageBits C ≤ 4531056 ∧ messageBytes C ≤ 566382 := by
  have m := retained s.law s.nz
  have hn := lt_of_lt_of_le (by norm_num : (0:ℝ) < 998665229/1000000000) m
  have a : (game G c).total ≠ 0 := joint_ne _ _ _ _ _ hn
  have b : Discrete (game G c) := integral _ _ _ _ _ (Discrete.power G s.finite _)
  have r : (game G c).qValue < 499999/1000000 :=
    ratio h m (restricted _ _ _ (payload c) (payload c) hn)
  obtain ⟨C,x,y,u,v,w,e⟩ := Discrete.table _ b
  have count := kraft (a:=bits c) s.length 2843 1424048 841480
  have x' := x.trans_le count
  have y' := y.trans_le count
  have u' := (u.trans (Fintype.card_fin _)).le
  have v' := (v.trans (Fintype.card_fin _)).le
  exact ⟨C,w.trans (Mirrors.co_one _ (parcel G c s (admissible c) (fun _ hx => hx.2)) a),
    e.trans_lt r,
    e.trans_lt (r.trans (by norm_num)),x',y',u',v',linden_caps C x' y' u' v'⟩

end MIPStar.GapFormal.HalfGap
end

/-! The table, both inspections and packing use one game and one strategy. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice Signal Connes.Dinur HalfGapRun
set_option maxHeartbeats 1200000
variable {X D I : Type} [Fintype X] [Fintype D] [Nonempty X]
  {G : Game X X D D} {a : Active X X} {k : X → X → Band}
  {d : WidthLaw I} {e : Codec d X D}

theorem uncapped_bound (ht : G.total ≠ 0) (hc : Comparison G)
    (b : Inspection G a k c0 r0 a0) (c : Inspection G a k c1 r1 a1) :
    (G.pow 2843).qValue ≤ 4965836489/9944987188 := by
  apply Game.qValue_le _ (by norm_num)
  intro ι κ _ _ _ _ S
  refine (win_tally G a k S).trans ?_
  by_cases lo : 0.49 ≤ tally G a k S 0
  · apply HalfGapRun.uncapped (tally_law G a k S ht) lo
    exact ⟨b.test ht hc (by decide) (by unfold Positive; decide) (by norm_num [a0]) S lo,
      c.test ht hc (by decide) (by unfold Positive; decide) (by norm_num [a1]) S lo⟩
  · exact (le_of_not_ge lo).trans (by norm_num)

end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costlindenprice.tex sec:lindenprice. The six same-trial
weights and the independent triple. The first five active roles are
P, J, A, C and B. The pilot I and the independent draws are never inspected. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open Connes.Dinur
set_option maxHeartbeats 1000000
open ScalePrice (Style)

abbrev Schedule := Band → ℝ

def Strong (q : Schedule) := ∀ i, 0 < q i

lemma Strong.nn {q : Schedule} (h : Strong q) : 0 ≤ q := fun i => (h i).le

lemma unit_nn : (0 : Schedule) ≤ 1 := fun _ => zero_le_one

/-! Exact terminal scores in units of the complete slot distribution. -/

namespace W

/-- Physical mass of the two-line test. -/
def P : ℝ := 51184428/100000000

/-- Physical mass of the line and batch test. -/
def J : ℝ := 23472891/100000000

/-- Mass of the uninspected batch pilot. -/
def I : ℝ := 2654744/100000000

/-- Physical mass of the line and full-prompt test. -/
def A : ℝ := 3516256/100000000

/-- Physical mass of the full and prefix test. -/
def C : ℝ := 14782859/100000000

/-- Physical mass of the cross comparison of full prompts. -/
def B : ℝ := 1614665/100000000

/-- Combined mass to redistribute between independent lines and batches. -/
def both : ℝ := (1542364+409994)/100000000

/-- Mass of full prompts in the independent component. -/
def F : ℝ := 821799/100000000

/-- Mixed line probability. This replaces the raw split of entries 7 and 8. -/
def u : ℝ := 2584773906048768722/3219138731732081163

/-- Independent line mass after applying the revised split. -/
def L := both*u

/-- Independent batch mass after applying the revised split. -/
def R := both*(1-u)

/-- Total independent prompt mass. -/
def ind := both+F

/-- Total mass of the five roles subject to inspection. -/
def work := P+J+A+C+B

/-- Unnormalized mass of a position remaining after inspection. -/
def U (q : Schedule) :=
  q .common*P+q .common*J+q .left*A+q .common*C+q .right*B+I+ind

/-- Style distribution of one independent prompt. -/
def ν : Style → ℝ
  | .line => L/ind
  | .batch => R/ind
  | .full => F/ind
  | .short => 0

/-- Marginal mass of each style before normalizing the skipped law. -/
def h (q : Schedule) : Style → ℝ
  | .line => q .common*(P+J/2)+q .left*A/2+L
  | .batch => I+q .common*(J/2)+R
  | .full => (q .left*A+q .common*C)/2+q .right*B+F
  | .short => q .common*(C/2)

/-- Ratio relative to the unnormalized law. Multiply by U on the fresh slot. -/
def d (q : Schedule) (t : Style) := ν t / h q t

/-- Symmetric average of the two endpoint density ratios. -/
def mid (q : Schedule) (i j : Style) := (d q i + d q j)/2

/-- All physical weights and both grouped masses are positive. -/
theorem positive : 0 < P ∧ 0 < J ∧ 0 < I ∧ 0 < A ∧ 0 < C ∧ 0 < B ∧
    0 < L ∧ 0 < R ∧ 0 < F ∧ 0 < ind ∧ 0 < work := by
  norm_num [P,J,I,A,C,B,L,R,F,ind,both,u,work]

/-- The unmodified slot has unit mass. -/
theorem total : U 1 = 1 := by
  norm_num [U,ind,P,J,I,A,C,B,both,F]

/-- Independent style probabilities sum to one. -/
theorem ν_sum : ν .line + ν .batch + ν .full = 1 := by
  norm_num [ν,L,R,F,ind,both,u]

/-- All independent style weights are nonnegative. -/
theorem ν_pos (i : Style) : 0 ≤ ν i := by
  cases i <;> norm_num [ν,L,R,F,ind,both,u]

/-- Every style has positive remaining mass at positive skip rate. -/
theorem h_pos {q : Schedule} (hq : Strong q) (i : Style) : 0 < h q i := by
  obtain ⟨p,j,_,a,c,b,l,z,f,_,_⟩ := positive
  have hi : 0 < I := positive.2.2.1
  have hc := hq .common
  have hl := hq .left
  have hr := hq .right
  cases i <;> unfold h <;> positivity

/-- The remaining mass is positive. -/
theorem U_pos {q : Schedule} (hq : 0 ≤ q) : 0 < U q := by
  obtain ⟨p,j,i,a,c,b,_,_,_,f,_⟩ := positive
  have hc : 0 ≤ q .common := hq _
  have hl : 0 ≤ q .left := hq _
  have hr : 0 ≤ q .right := hq _
  unfold U
  positivity

/-- The symmetric density ratio is nonnegative. -/
theorem mid_nn {q : Schedule} (hq : Strong q) (i j : Style) : 0 ≤ mid q i j :=
  div_nonneg (add_nonneg (div_nonneg (ν_pos _) (h_pos hq _).le)
    (div_nonneg (ν_pos _) (h_pos hq _).le)) (by norm_num)

/-- The density ratio recovers the independent style weight. -/
theorem apply_density {q : Schedule} (hq : Strong q) (i : Style) :
    h q i*d q i = ν i := mul_div_cancel₀ _ (h_pos hq i).ne'

/-- Conditional second moment on two independent prompts. -/
def moment (q : Schedule) :=
  let a := d q .line
  let b := d q .batch
  let c := d q .full
  (ν .line*a^2+ν .batch*b^2+ν .full*c^2+
      (ν .line*a+ν .batch*b+ν .full*c)^2)/2

/-- Before integrating out the hidden role, skip weight times the midpoint. -/
def second (q : Schedule) :=
  q .common^2*(P*(mid q .line .line)^2 + J*(mid q .line .batch)^2 +
    C*(mid q .full .short)^2) + q .left^2*A*(mid q .line .full)^2 +
    q .right^2*B*(mid q .full .full)^2 + I*(mid q .batch .batch)^2 + ind*moment q
open HalfGapRun
set_option maxHeartbeats 4000000

theorem var0 : second (rate c0.base) - 1 ≤ r0.var := by
  norm_num [second,mid,moment,d,h,ν,L,R,ind,P,J,I,A,C,B,both,F,u,
    rates,c0,r0,Sieve.den]

theorem var1 : second (rate c1.base) - 1 ≤ r1.var := by
  norm_num [second,mid,moment,d,h,ν,L,R,ind,P,J,I,A,C,B,both,F,u,
    rates,c1,r1,Sieve.den]

end W
end MIPStar.GapFormal.HalfGap
end

/-! Dinur/paper/costdirect.tex sec:direct, costreuse.tex sec:reuse and costlindenprice.tex
sec:lindenprice. Start with oriented same-trial draws. Each is then assigned to the physical
players by a fair coin. No tag is added to a question. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap
open ScalePrice (Style fair fair_E fair_swap)
open Signal Finset Connes.Dinur
set_option maxHeartbeats 1000000
variable {X D : Type} [Fintype X]

/-- The six oriented laws already include the uniform choice of endpoint where applicable. The
prefix includes its own uniform stage index (sec:direct). -/
structure Menu (X : Type) [Fintype X] where
  side : Style → Draw X
  P : Draw (X × X)
  J : Draw (X × X)
  I : Draw (X × X)
  A : Draw (X × X)
  C : Draw (X × X)
  B : Draw (X × X)

namespace Menu
variable (m : Menu X)

/-- B always has X in the first position and Y in the second. The full marginal is their average,
just as on A and C (sec:direct). -/
structure Valid : Prop where
  p : ScalePrice.Marginals m.P (m.side .line) (m.side .line)
  j : ScalePrice.Marginals m.J (m.side .line) (m.side .batch)
  i : ScalePrice.Marginals m.I (m.side .batch) (m.side .batch)
  a : ScalePrice.Marginals m.A (m.side .line) (m.side .full)
  c : ScalePrice.Marginals m.C (m.side .full) (m.side .short)
  b : ∀ f, (fair m.B).E (fun z => f z.1) = (m.side .full).E f

/-- The unchanged independent law on an individual side (sec:direct). -/
def ν : Draw X where
  w i := W.ν .line*(m.side .line).w i + W.ν .batch*(m.side .batch).w i +
    W.ν .full*(m.side .full).w i
  pos i := add_nonneg (add_nonneg (mul_nonneg (W.ν_pos _) ((m.side _).pos _))
    (mul_nonneg (W.ν_pos _) ((m.side _).pos _)))
    (mul_nonneg (W.ν_pos _) ((m.side _).pos _))
  total := by
    simp only [sum_add_distrib,← Finset.mul_sum,BridgeJoin.Law.total,mul_one,W.ν_sum]

/-- Expand the independent prompt average over the three supported styles (sec:direct). -/
lemma nu_E (f : X → ℝ) :
    m.ν.E f = W.ν .line*(m.side .line).E f + W.ν .batch*(m.side .batch).E f +
      W.ν .full*(m.side .full).E f := by
  simp only [Draw.E,ν,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

/-- Pair two independent prompts with the common marginal (sec:direct). -/
def independent := m.ν.product m.ν

/-- The first independent prompt has the prescribed marginal (sec:direct). -/
lemma ind_left (f : X → ℝ) : m.independent.E (fun z => f z.1) = m.ν.E f := by
  simp only [independent,Draw.product_E,Draw.const]

/-- The two independent prompts are exchangeable (sec:direct). -/
lemma ind_swap (f : X × X → ℝ) :
    m.independent.E (fun z => f z.swap) = m.independent.E f := by
  rw [independent,Draw.product_E,Draw.product_E]
  exact m.ν.flip m.ν (fun x y => f (y,x))

end Menu
end MIPStar.GapFormal.HalfGap
end
