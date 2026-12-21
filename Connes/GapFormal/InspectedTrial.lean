import Connes.GapFormal.OneMask

/-! Dinur/paper/costrest.tex eq:inspect. A swap of the uninspected positions
realizes exactly the fresh law m/U. This does not condition on the
answers or provide the players with an inspection flag. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Independent hiding Sample Play

section
open Signal Finset Function
set_option maxHeartbeats 1000000

variable {n : ℕ} {X Y A B : Type}

/-- Exchange the uninspected coordinates of two samples. -/
def swapFree (T : Finset (Fin n)) (p : Sample n X Y × Sample n X Y) :=
  (fixAt T p.1 p.2,fixAt T p.2 p.1)

/-- Swapping the uninspected coordinates twice restores both strings. -/
lemma swap_inv (T : Finset (Fin n)) : Involutive (swapFree (X := X) (Y := Y) T) := by
  rintro ⟨z,y⟩
  apply Prod.ext <;> funext i <;> by_cases h : i ∈ T <;> simp [swapFree,fixAt,h]

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {G : Game X Y A B} {a : Active X Y} {q : ℝ}

/-- A conditional game for the uninspected slots. The predicate of H plays no role in the
distributional identity or in UnitCost. -/
structure SkipLaw (G H : Game X Y A B) (a : Active X Y) (q : ℝ) (U : ℝ) : Prop where
  total : H.total ≠ 0
  eq : ∀ x y, H.μ x y = G.μ x y * Coin.skip q (a.prob x y) / U

/-- Inspection-mask probability conditional on the visible question string. -/
def maskProb (a : Active X Y) (q : ℝ) (b : Mask n) (z : Sample n X Y) :=
  Coin.mass (Coin.inspect (a.word z) q) b

variable {H : Game X Y A B} {U : ℝ}
namespace SkipLaw
variable (h : SkipLaw G H a q U) (b : Mask n)
include h

omit [Fintype A] [Fintype B] in
/-- Swapping the uninspected coordinates preserves the weighted pair of sample laws. -/
private lemma preserve (p : Sample n X Y × Sample n X Y) :
    let v := swapFree (Coin.inspected b) p
    prob (copies n G) v.1 * maskProb a q b v.1 * prob (copies n H) v.2 =
      prob (copies n G) p.1 * maskProb a q b p.1 * prob (copies n H) p.2 := by
  simp only [prob,maskProb,Coin.mass,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases e : b i with
  | true => simp [swapFree,fixAt,Coin.inspect,Active.word,Coin.inspected,e]
  | false =>
    simp only [swapFree,fixAt,Coin.inspect,Active.word,Coin.inspected,mem_filter,mem_univ,e,
      Bool.false_eq_true,and_false,if_false,h.eq]
    ring

/-- Integrate an arbitrary statistic, including the full conditional play. -/
theorem resample (f : Sample n X Y → ℝ) :
    expect (copies n G) (fun z => maskProb a q b z *
      expect (copies n H) (fun y => f (fixAt (Coin.inspected b) z y))) =
    expect (copies n G) (fun z => maskProb a q b z * f z) := by
  let F := fun p : Sample n X Y × Sample n X Y =>
    prob (copies n G) p.1 * maskProb a q b p.1 * prob (copies n H) p.2 * f p.1
  let σ := Involutive.toPerm _ (swap_inv (X:=X) (Y:=Y) (Coin.inspected b))
  have e := Equiv.sum_comp σ F
  have he (p) : F (σ p) =
      prob (copies n G) p.1 * maskProb a q b p.1 * prob (copies n H) p.2 * f (fixAt (Coin.inspected b) p.1 p.2) :=
    congrArg (· * f (fixAt (Coin.inspected b) p.1 p.2)) (h.preserve b p)
  have hn : ∑ y : Sample n X Y, prob (copies n H) y = 1 := by
    simpa only [Independent.expect,mul_one] using expect_const (copies n H) (fun _ => h.total) 1
  simp only [he] at e
  simp only [F,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,← Finset.mul_sum,hn,mul_one] at e
  simp only [Independent.expect,Finset.mul_sum]
  simpa only [mul_assoc,Finset.mul_sum] using e

end SkipLaw

end

/-! Return the surviving mass and
the payment to the actual law, on arbitrary joint quantum answers. -/
open Signal Connes.Dinur Connes.Dinur.Bridge Finset
open Connes.Dinur.BridgeJoin (pair)
open scoped MatrixOrder
set_option maxHeartbeats 1200000

section
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (a : Active X Y) (S : Play n X Y A B ι κ)
  (q : ℝ) (k : X → Y → A → B → ℝ)
open scoped Classical

/-- The joint mass of a specified mask and passing its inspections. -/
def passMask (b : Mask n) :=
  expect (copies n G) (fun z => maskProb a q b z * given G S (Coin.inspected b) z)

/-- The payment, averaged over the complete mask. -/
def payment (b : Mask n) :=
  expect (copies n G) (fun z => maskProb a q b z * score G S k (Coin.inspected b) z)

/-- The averaged inspection-mask probabilities sum to one. -/
theorem masks_one (ht : G.total ≠ 0) :
    ∑ b : Mask n, expect (copies n G) (maskProb a q b) = 1 := by
  rw [← expect_sum (copies n G) (fun z b => maskProb a q b z)]
  simp only [maskProb,Coin.normalize_inspect,expect_const (copies n G) (fun _ => ht)]

/-- Evaluate one mask's pass probability by keeping its mass on accepting outcomes. -/
lemma pass_one (b : Mask n) :
    passMask G a S q b = playMean G S (fun z u v =>
      Coin.mass (Coin.kept (a.word z) (checks G z u v) q) b) := by
  unfold passMask playMean given
  congr 1
  funext z
  simp only [Finset.mul_sum,Coin.kept_mass]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [AllAt,checks,maskProb]
  by_cases h : ∀ i ∈ Coin.inspected b, G.V (z i).1 (z i).2 (u i) (v i) = true
  · rw [if_pos h,if_pos h]
    ring
  · rw [if_neg h,if_neg h]
    ring

/-- The sum over passing masks is the joint survival probability. -/
theorem masks_pass : (∑ b, passMask G a S q b) = passed G a S q := by
  simp_rw [pass_one]
  rw [playMean_sum]
  simp only [passed,Coin.pass_mask]

/-- Charge the uninspected positions on exactly the outcomes surviving this mask. -/
theorem payment_eq (b : Mask n) :
    payment G a S q k b = playMean G S (fun z u v =>
      Coin.mass (Coin.kept (a.word z) (checks G z u v) q) b *
        ∑ i ∈ (Coin.inspected b)ᶜ, k (z i).1 (z i).2 (u i) (v i)) := by
  unfold payment playMean score scoreAt
  congr 1
  funext z
  simp only [Finset.mul_sum,Coin.kept_mass]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  simp only [AllAt,checks,maskProb]
  by_cases h : ∀ i ∈ Coin.inspected b, G.V (z i).1 (z i).2 (u i) (v i) = true
  · rw [if_pos h,if_pos h]
    ring
  · rw [if_neg h,if_neg h]
    ring

end

/-! Combine the active loss and the
change of measure in one price on the normalized skip distribution. -/
section
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (a : Active X Y) (S : Play n X Y A B ι κ)
  (q : ℝ) (r : Transfer.Rates) (p : Transfer.Price) (w : X → Y → ℝ)

/-- Payment on one remaining outcome. The skip probability is positive even on pairs that can
only have come from active roles. -/
def charge (x : X) (y : Y) (u : A) (v : B) :=
  (r.gap*w x y - p.h*((if G.V x y u v then 0 else a.prob x y)*q)) /
    Coin.skip q (a.prob x y)

/-- Dropping the local inspection only increases the shifted payment. The loss term is exact
after integrating out the active coins. -/
theorem payment_ge (hq : 0 < q) (hu : q ≤ 1) (hw : ∀ x y, 0 ≤ w x y) :
    r.gap*weighted G a S w q - p.h*rejected G a S q ≤
      ∑ b, payment G a S q (charge G a q r p w) b := by
  simp_rw [payment_eq]
  rw [playMean_sum,weighted_eq,rejected,← mean_scale,← mean_scale G S p.h,← mean_sub]
  apply mean_mono
  intro z u v
  rw [mul_left_comm,Finset.mul_sum]
  refine Coin.fund (a.word z) (checks G z u v) (a.word_bounds z) ⟨hq.le,hu⟩
    (fun i => r.gap*w (z i).1 (z i).2)
    (fun i => charge G a q r p w (z i).1 (z i).2 (u i) (v i)) p.h
    (fun _ => mul_nonneg r.gd (hw _ _)) ?_
  intro i
  unfold charge
  exact mul_div_cancel₀ _ (Coin.skip_pos hq (a.word_bounds z i)).ne'

end

/-! Sum the entropy budgets for the
actual mask law. The common tangent becomes exact at the global mass. -/
section
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] {G H : Game X Y A B} {a : Active X Y}
  {q t U p : ℝ} {k : X → Y → A → B → ℝ} (S : Play n X Y A B ι κ)

/-- An affine bound valid for each mask separately. -/
theorem UnitCost.integrate (h : UnitCost H k t) (l : SkipLaw G H a q U)
    (hc : Comparison G) (hq : q ∈ Set.Icc (0:ℝ) 1) (hn : 0 ≤ t) (hp : 0 < p)
    (b : Mask n) :
    payment G a S q k b ≤
      t * (2*(p*expect (copies n G) (maskProb a q b)-(Real.log p+1)*passMask G a S q b)) := by
  let T := Coin.inspected b
  unfold payment passMask
  rw [← l.resample b (score G S k T),← l.resample b (given G S T),
    ← expect_scale,← expect_scale (copies n G) (Real.log p+1),← expect_sub,
    ← expect_scale (copies n G) 2,← expect_scale (copies n G) t]
  apply expect_mono
  intro z
  have hz : 0 ≤ maskProb a q b z := Coin.inspect_nn _ (a.word_bounds z) hq _
  refine (mul_le_mul_of_nonneg_left (h.mask S l.total hc hn hp T z) hz).trans_eq ?_
  unfold budget T
  ring

/-- Whole inspection inequality with one entropy charge and the tilted mass. -/
theorem UnitCost.all (h : UnitCost H k t) (l : SkipLaw G H a q U)
    (ht : G.total ≠ 0) (hc : Comparison G) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hn : 0 ≤ t) (hp : 0 < passed G a S q) :
    (∑ b, payment G a S q k b) ≤
      t * (2*(-passed G a S q*Real.log (passed G a S q))) := by
  have he := sum_le_sum (s := univ) fun b _ => h.integrate S l hc hq hn hp b
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,masks_one _ _ q ht,masks_pass] at he
  exact he.trans_eq (by ring)

end

/-! All hypotheses of DirectTrial for
the same joint measurement and the correct count moments, conditional
only on the one-position inequality and the indicated question laws. -/
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
open Connes.Dinur.Transfer Connes.Dinur.Inspect Real

variable {G : Game X Y A B} {a : Active X Y} {c : Inspect.Row} {r : Rates} {p : Price}

section
variable [Nonempty X] [Nonempty Y]

/-- A law for a remaining (skipped) position, its tilt and the local price. -/
structure Inspected (G : Game X Y A B) (a : Active X Y) (c : Inspect.Row)
    (r : Rates) (p : Price) where
  H : Game X Y A B
  U : ℝ
  w : X → Y → ℝ
  skip : SkipLaw G H a c.q U
  positive : ∀ x y, 0 ≤ w x y
  normalized : avg G w = 1
  variance : avg G (fun x y => (1-w x y)^2) ≤ r.var
  cost : UnitCost H (charge G a c.q r p w) p.t

end

/-- The assumed mass at zero failures ensures a positive inspection probability at most one. -/
private lemma pass_bounds (S : Play n X Y A B ι κ) (ht : G.total ≠ 0)
    (hq : 0 < c.q) (hu : c.q ≤ 1) (h : 0.49 ≤ law G a S 0) :
    passed G a S c.q ∈ Set.Ioc (0:ℝ) 1 := by
  have d := law_counts G a S ht
  constructor
  · rw [← law_pass]
    have h₀ : law G a S 0 * c.q^0 ≤ c.pass n (law G a S) :=
      single_le_sum (f:=fun f => law G a S f*c.q^f)
        (fun f hf => mul_nonneg (d.pos f (Nat.le_of_lt_succ (mem_range.mp hf))) (by positivity))
        (show 0 ∈ range (n+1) by simp)
    rw [pow_zero,mul_one] at h₀
    linarith only [h,h₀]
  · exact le_trans (mean_mono G S (g:=fun _ _ _ => 1) fun z u v =>
      (Coin.pass_bounds _ _ _ (a.word_bounds z) ⟨hq.le,hu⟩).2) (playMean_one G S ht).le

/-- Divide the whole cost estimate by the same positive normalizer. -/
private lemma divide {t v k s d m : ℝ} (hm : 0 < m)
    (h : t*v-k*s ≤ d) : t*(v/m) ≤ k*(s/m)+d/m := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) hm.le

/-- Derive the direct count test for the given strategy when its zero-failure mass is at least
0.49. -/
theorem Inspected.test [Nonempty X] [Nonempty Y]
    (d : Inspected G a c r p) (ht : G.total ≠ 0) (hc : Comparison G) (hn : 0 < n)
    (hq : 0 < c.q) (hu : c.q ≤ 1) (hp : 0 ≤ p.t)
    (S : Play n X Y A B ι κ) (h : 0.49 ≤ law G a S 0) :
    c.Test n n (law G a S) r p := by
  have hq' : c.q ∈ Set.Icc (0:ℝ) 1 := ⟨hq.le,hu⟩
  obtain ⟨hl,hh⟩ := pass_bounds S ht hq hu h
  have e := (payment_ge G a S _ r p d.w hq hu d.positive).trans
    (d.cost.all S d.skip ht hc hq' hp hl)
  have h₁ : 0 < (n:ℝ) := by positivity
  rw [Inspect.Row.Test,law_pass,law_loss]
  refine ⟨⟨weighted G a S d.w c.q/n,
    2*(-passed G a S c.q*log (passed G a S c.q))/n,
    div_nonneg (weighted_nn G a S d.w hq' d.positive) h₁.le,
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hl.le) (log_nonpos hl.le hh))) h₁.le,
    ?_,paid_covariance G a S d.w ht hn hq' d.normalized d.variance,
    (mul_div_cancel₀ _ h₁.ne').le⟩⟩
  rw [sub_sub_cancel,← mul_div_assoc p.t]
  exact divide h₁ e

end MIPStar.GapFormal.ScalePrice
