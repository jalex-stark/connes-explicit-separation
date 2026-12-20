import Connes.GapFormal.Average
import Mathlib.Algebra.QuadraticDiscriminant

/-! PRODUCT_CODE.md §§2, 4 and correl.tex, lem:correlated.
Mix the joint question law with the product of its marginals, privately.
The same computation treats equal and three-fifths mixtures. -/
noncomputable section
namespace MIPStar.GapFormal.Law
open Finset
open scoped Classical
set_option maxHeartbeats 1000000

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  (G : Game X Y A B) (r : Set.Icc (0:ℝ) 1)

/-- Alice's marginal (PRODUCT_CODE.md §2). -/
def row (x : X) := ∑ y, G.μ x y
/-- Bob's marginal (PRODUCT_CODE.md §2). -/
def col (y : Y) := ∑ x, G.μ x y

/-- The row marginal has total mass one (PRODUCT_CODE.md §2). -/
lemma row_sum (ht : G.total ≠ 0) : ∑ x, row G x = 1 := G.sum_μ ht

/-- The column marginal has total mass one (PRODUCT_CODE.md §2). -/
lemma col_sum (ht : G.total ≠ 0) : ∑ y, col G y = 1 :=
  (sum_comm (f:=fun y x => G.μ x y)).trans (G.sum_μ ht)

/-- Each row mass is nonnegative (PRODUCT_CODE.md §2). -/
lemma row_pos (x : X) : 0 ≤ row G x := sum_nonneg fun y _ => G.μ_nonneg x y

/-- Each column mass is nonnegative (PRODUCT_CODE.md §2). -/
lemma col_pos (y : Y) : 0 ≤ col G y := sum_nonneg fun x _ => G.μ_nonneg x y

/-- On every pair in the original support the test is unchanged, even on an independent draw. Off
support every answer is accepted (PRODUCT_CODE.md §2). -/
def half : Game X Y A B where
  w x y := (G.μ x y + row G x * col G y)/2
  w_nonneg x y := div_nonneg
    (add_nonneg (G.μ_nonneg x y) (mul_nonneg (row_pos G x) (col_pos G y))) (by norm_num)
  V x y a b := if G.μ x y = 0 then true else G.V x y a b

/-- Off-support pairs use two identical constants in an enlarged comparison alphabet
(PRODUCT_CODE.md §2). -/
theorem compare (h : Comparison G) : Comparison (half G) := by
  obtain ⟨C,_,f,g,k⟩ := h
  refine ⟨Option C,inferInstance,fun x y a => if G.μ x y = 0 then none else some (f x y a),
    fun x y b => if G.μ x y = 0 then none else some (g x y b),?_⟩
  intro x y a b
  by_cases l : G.μ x y = 0 <;> simp [half,l,k]

/-- Keep the original test on the original support and accept outside it, as in
PRODUCT_CODE.md §4. The mixing coin is private. -/
def weighted : Game X Y A B where
  w x y := r.val*G.μ x y + (1-r.val)*(row G x*col G y)
  w_nonneg x y := add_nonneg (mul_nonneg r.2.1 (G.μ_nonneg x y))
    (mul_nonneg (sub_nonneg.mpr r.2.2) (mul_nonneg (row_pos G x) (col_pos G y)))
  V := (half G).V

/-- The three-fifths mixture of PRODUCT_CODE.md §4. -/
def threeFifths := weighted G ⟨3/5, by norm_num, by norm_num⟩

/-- Identify the half-sum formula with the general private mixture. -/
theorem half_eq : half G = weighted G ⟨1/2,by norm_num,by norm_num⟩ := by
  simp only [half, weighted, Game.mk.injEq, and_true]
  funext x y
  ring

/-- The reweighted question law in PRODUCT_CODE.md §4 has total mass one. -/
lemma weighted_total (ht : G.total ≠ 0) : (weighted G r).total = 1 := by
  simp only [Game.total,weighted,sum_add_distrib,← mul_sum,col_sum G ht,mul_one]
  rw [G.sum_μ ht,row_sum G ht]
  ring

/-- Compute the exact normalized law of the mixture in PRODUCT_CODE.md §4. -/
lemma weighted_rule (ht : G.total ≠ 0) (x : X) (y : Y) :
    (weighted G r).μ x y = r.val*G.μ x y + (1-r.val)*(row G x*col G y) := by
  rw [Game.μ,weighted_total G r ht,div_one]
  rfl

/-- Decompose the expectation in PRODUCT_CODE.md §4 by its private coin. -/
lemma weighted_split (ht : G.total ≠ 0) (f : X → Y → ℝ) :
    avg (weighted G r) f = r.val*avg G f + (1-r.val)*∑ x, ∑ y, row G x*col G y*f x y := by
  simp only [avg,weighted_rule G r ht,add_mul,mul_assoc r.val,mul_assoc (1-r.val),
    sum_add_distrib,← mul_sum]

omit [Fintype A] [Fintype B] in
/-- Factor a separated observable under the product of the marginals. -/
lemma product (f : X → ℝ) (g : Y → ℝ) :
    (∑ x, ∑ y, row G x*col G y*(f x*g y)) =
      avg G (fun x _ => f x) * avg G (fun _ y => g y) := by
  have l : avg G (fun x _ => f x) = ∑ x, row G x*f x := by
    simp only [avg,row,sum_mul]
  have h : avg G (fun _ y => g y) = ∑ y, col G y*g y := by
    simp only [avg,col,sum_mul]
    rw [sum_comm]
  rw [l,h,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by ring

/-- The mixture in PRODUCT_CODE.md §4 preserves the left marginal. -/
lemma weighted_left (ht : G.total ≠ 0) (f : X → ℝ) :
    avg (weighted G r) (fun x _ => f x) = avg G (fun x _ => f x) := by
  have h := product G f (fun _ => 1)
  simp only [avg_const G ht,mul_one] at h
  rw [weighted_split G r ht,h]
  ring

/-- The mixture in PRODUCT_CODE.md §4 preserves the right marginal. -/
lemma weighted_right (ht : G.total ≠ 0) (g : Y → ℝ) :
    avg (weighted G r) (fun _ y => g y) = avg G (fun _ y => g y) := by
  have h := product G (fun _ => 1) g
  simp only [avg_const G ht,one_mul] at h
  rw [weighted_split G r ht,h]
  ring

/-- The independent part contributes zero centered covariance in lem:correlated. -/
theorem weighted_correlation {ρ : ℝ} (h : Correlation G ρ) (ht : G.total ≠ 0) :
    Correlation (weighted G r) (r.val*ρ) := by
  intro f g hf hg
  rw [weighted_left G r ht] at hf
  rw [weighted_right G r ht] at hg
  rw [weighted_split G r ht,product,hf,zero_mul,mul_zero,add_zero,abs_mul,
    abs_of_nonneg r.2.1,weighted_left G r ht (fun x => f x^2),
    weighted_right G r ht (fun y => g y^2)]
  exact (mul_le_mul_of_nonneg_left (h f g hf hg) r.2.1).trans_eq (by ring)

/-- Cauchy–Schwarz on the joint law, also when one second moment vanishes. -/
theorem unit : Correlation G 1 := by
  intro f g _ _
  have h (t : ℝ) := avg_nn G (fun x y => sq_nonneg (t * f x - g y))
  simp only [sub_sq, mul_pow, mul_assoc, avg_add, avg_sub, avg_scale] at h
  have z := discrim_le_zero (a := avg G (fun x _ => f x^2))
    (b := -2 * avg G (fun x y => f x * g y)) (c := avg G (fun _ y => g y^2))
    (fun t => by linarith only [h t])
  unfold discrim at z
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_mul,sq_abs,mul_pow,Real.sq_sqrt (avg_nn G (fun _ _ => sq_nonneg _)),
    Real.sq_sqrt (avg_nn G (fun _ _ => sq_nonneg _))]
  linarith only [z]

variable {p : Corr X Y A B}

/-- Success on a fixed pair of questions (PRODUCT_CODE.md §2). -/
def score (G : Game X Y A B) (p : Corr X Y A B) (x : X) (y : Y) :=
  ∑ a, ∑ b, if G.V x y a b then p x y a b else 0

/-- A perfect correlation succeeds on every pair of positive mass (PRODUCT_CODE.md §2). -/
lemma supported (ht : G.total ≠ 0) (hp : p.IsProb) (h : G.winProb p = 1)
    {x : X} {y : Y} (k : G.μ x y ≠ 0) : score G p x y = 1 := by
  let w (x : X) (y : Y) := G.μ x y*(1-score G p x y)
  have hw (x y) : 0 ≤ w x y := mul_nonneg (G.μ_nonneg _ _)
    (sub_nonneg.mpr (G.winSum_mem hp x y).2)
  have e : ∑ x, ∑ y, w x y = 0 := by
    simp only [w,mul_sub,mul_one,sum_sub_distrib,G.sum_μ ht]
    exact sub_eq_zero.mpr h.symm
  have hx := (sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg
    (fun y _ => hw x y))).mp e x (mem_univ _)
  have hy := (sum_eq_zero_iff_of_nonneg (fun y _ => hw x y)).mp hx y (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left k)).symm

/-- Both verifiers have the same score on the original support (PRODUCT_CODE.md §2). -/
lemma same (x : X) (y : Y) (k : G.μ x y ≠ 0) :
    score (half G) p x y = score G p x y := by simp only [score,half,if_neg k]

/-- The score on the old law ignores the automatically accepted pairs (PRODUCT_CODE.md §4). -/
lemma original (p : Corr X Y A B) : avg G (score (half G) p) = G.winProb p := by
  change avg G _ = avg G (score G p)
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : G.μ x y = 0
  · simp only [h,zero_mul]
  rw [same G x y h]

/-- On the independent branch the success probability is at most one. -/
theorem weighted_finite {δ : ℝ} (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ) :
    (weighted G r).qValue ≤ 1-r.val*δ := by
  have lo := mul_le_mul_of_nonneg_left (G.qValue_nonneg.trans hq) r.2.1
  refine Game.qValue_le _ (by linarith only [lo,r.2.2]) ?_
  intro ι κ _ _ _ _ S
  change avg (weighted G r) (score (half G) S.corr) ≤ _
  rw [weighted_split G r ht,original]
  have b : ∑ x, ∑ y, row G x*col G y*score (half G) S.corr x y ≤ 1 := by
    calc
      _ ≤ ∑ x, ∑ y, row G x * col G y :=
        sum_le_sum fun x _ => sum_le_sum fun y _ =>
          mul_le_of_le_one_right (mul_nonneg (row_pos G x) (col_pos G y))
            ((half G).winSum_mem S.corr_isProb x y).2
      _ = 1 := by simp only [← mul_sum,col_sum G ht,mul_one,row_sum G ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((G.le_qValue S).trans hq) r.2.1)
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr r.2.2))).trans_eq (by ring)

/-- Perfect play remains perfect on the joint support and wins automatically elsewhere. -/
theorem weighted_perfect [Nonempty A] [Nonempty B] (hc : G.coValue = 1) :
    (weighted G r).coValue = 1 := by
  obtain ⟨H,_,_,_,S,k⟩ := G.coValue_attained
  have ht := Connes.Amplify.nonzero_of_perfect G hc
  have e (x : X) (y : Y) : score (half G) S.corr x y = 1 := by
    by_cases h : G.μ x y = 0
    · simpa only [score,half,if_pos h,if_true] using S.corr_isProb.sum_eq_one x y
    · exact (same G x y h).trans (supported G ht S.corr_isProb (k.trans hc) h)
  refine le_antisymm (weighted G r).coValue_le_one (le_trans ?_ ((weighted G r).le_coValue S))
  change 1 ≤ avg (weighted G r) (score (half G) S.corr)
  rw [show score (half G) S.corr = fun _ _ => 1 from funext fun x => funext (e x)]
  exact (avg_const _ ((weighted_total G r ht).trans_ne one_ne_zero) _).ge

/-- The four hypotheses for independent repetition after changing the law. -/
theorem bounds [Nonempty A] [Nonempty B] {δ : ℝ}
    (cmp : Comparison G) (hq : G.qValue ≤ 1-δ) (hc : G.coValue = 1) :
    Comparison (weighted G r) ∧ Correlation (weighted G r) r.val ∧
    (weighted G r).qValue ≤ 1-r.val*δ ∧ (weighted G r).coValue = 1 := by
  have ht := Connes.Amplify.nonzero_of_perfect G hc
  have c := weighted_correlation G r (unit G) ht
  rw [mul_one] at c
  exact ⟨compare G cmp,c,weighted_finite G r ht hq,weighted_perfect G r hc⟩

end MIPStar.GapFormal.Law
