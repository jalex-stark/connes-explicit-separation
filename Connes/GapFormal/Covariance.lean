import Connes.GapFormal.Density
import Connes.GapFormal.Subsets

/-! Dinur/paper/costexpose.tex, eq:nu. The probability of the inspected event
given all questions is an arbitrary function in [0,1]. It can depend on every
question in both words. Average its covariance before applying Cauchy. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Independent hiding Sample
open Finset Function
set_option maxHeartbeats 1000000

variable {n j : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] (G : Game X Y A B)

/-- Average over both the random subset and the word of question pairs (eq:nu). -/
def mixed (j : ℕ) (f : Finset (Fin n) → Sample n X Y → ℝ) : ℝ :=
  layer j fun T => expect (copies n G) (f T)

omit [Fintype A] [Fintype B] in
/-- Subtraction under the joint average of a set and a question string (eq:nu). -/
lemma mixed_sub (f g : Finset (Fin n) → Sample n X Y → ℝ) :
    mixed G j (fun T z => f T z - g T z) = mixed G j f - mixed G j g := by
  simp only [mixed, expect_sub, layer_sub]

omit [Fintype A] [Fintype B] in
/-- Factor a scalar out of the joint set and question average (eq:nu). -/
lemma mixed_scale (b : ℝ) (f : Finset (Fin n) → Sample n X Y → ℝ) :
    mixed G j (fun T z => b * f T z) = b * mixed G j f := by
  simp only [mixed, expect_scale, layer_scale]

/-- The joint average preserves an inequality on every set in the layer (eq:nu). -/
lemma mixed_mono {f g : Finset (Fin n) → Sample n X Y → ℝ}
    (h : ∀ T, T.card = j → ∀ z, f T z ≤ g T z) :
    mixed G j f ≤ mixed G j g := layer_mono fun T hT => expect_mono (copies n G) (h T hT)

omit [Fintype A] [Fintype B] in
/-- Combine the two averages over tested sets and questions (eq:nu). -/
private lemma product_sum (j : ℕ) (f : Finset (Fin n) → Sample n X Y → ℝ) :
    mixed G j f = ∑ a ∈ sets n j ×ˢ (univ : Finset (Sample n X Y)),
      prob (copies n G) a.2 / (sets n j).card * f a.1 a.2 := by
  simp only [mixed, layer, Independent.expect, sum_product, div_mul_eq_mul_div, ← sum_div]

/-- Cauchy in the product of the subset law and the question law (eq:nu). -/
theorem mixed_cs (j : ℕ) (f g : Finset (Fin n) → Sample n X Y → ℝ) :
    mixed G j (fun T z => f T z * g T z) ^ 2 ≤
      mixed G j (fun T z => f T z ^ 2) * mixed G j (fun T z => g T z ^ 2) := by
  have pos (z : Sample n X Y) : 0 ≤ prob (copies n G) z / (sets n j).card :=
    div_nonneg (prod_nonneg fun _ _ => G.μ_nonneg ..) (by positivity)
  rw [product_sum, product_sum, product_sum]
  exact sum_sq_le_sum_mul_sum_of_sq_eq_mul _
    (fun _ _ => mul_nonneg (pos _) (sq_nonneg _))
    (fun _ _ => mul_nonneg (pos _) (sq_nonneg _)) (fun _ _ => by ring)

/-- A constant is unchanged by averaging over a nonempty layer and the normalized law (eq:nu). -/
lemma mixed_const (ht : G.total ≠ 0) (hj : j ≤ n) (x : ℝ) :
    mixed G j (fun (_ : Finset (Fin n)) _ => x) = x := by
  simp only [mixed, expect_const (copies n G) (fun _ => ht), layer_const hj]

/-- The variance of a bounded success fraction is at most its Bernoulli variance (eq:nu). -/
private lemma mixed_var (ht : G.total ≠ 0) (hj : j ≤ n)
    (f : Finset (Fin n) → Sample n X Y → ℝ) (hf : ∀ T z, f T z ∈ Set.Icc (0:ℝ) 1) :
    mixed G j (fun T z => (f T z - mixed G j f)^2) ≤ mixed G j f * (1-mixed G j f) := by
  let p := mixed G j f
  have h : mixed G j (fun T z => (f T z - p)^2) ≤
      mixed G j (fun T z => f T z - 2*p*f T z - (-(p^2))) := by
    apply mixed_mono
    intro T _ z
    nlinarith only [(hf T z).1,(hf T z).2]
  rw [mixed_sub, mixed_sub, mixed_scale, mixed_const G ht hj] at h
  exact h.trans_eq (by dsimp [p]; ring)

/-- The covariance price in eq:nu with no symmetry hypothesis on the play. -/
theorem covariance (ht : G.total ≠ 0) (hj : j ≤ n) (w : X → Y → ℝ)
    (hw : avg G w = 1) {σ : ℝ} (hv : avg G (fun x y => (1-w x y)^2) ≤ σ)
    (f : Finset (Fin n) → Sample n X Y → ℝ) (hf : ∀ T z, f T z ∈ Set.Icc (0:ℝ) 1) :
    mixed G j (fun T z => f T z * fluctuation (fun x y => 1-w x y) Tᶜ z) ^ 2 ≤
      (((n:ℝ)-j)*σ) * (mixed G j f * (1-mixed G j f)) := by
  let d x y := 1-w x y
  have hd : avg G d = 0 := by unfold d; rw [avg_sub,avg_const G ht,hw,sub_self]
  let g (T : Finset (Fin n)) := fluctuation d Tᶜ
  have hz : mixed G j g = 0 := by
    simp only [mixed,g,zero_fluctuation G ht d hd,layer_const hj]
  have hv' : mixed G j (fun T z => g T z ^ 2) ≤ ((n:ℝ)-j)*σ := by
    rw [← layer_const hj (((n:ℝ)-j)*σ)]
    apply layer_mono
    intro T hT
    dsimp only [g]
    rw [second_fluctuation G ht d hd, compl_size hT]
    exact mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (by exact_mod_cast hj))
  have h := mixed_cs G j (fun T z => f T z - mixed G j f) g
  simp only [sub_mul, mixed_sub, mixed_scale, hz, mul_zero, sub_zero] at h
  rw [mul_comm]
  have hg : 0 ≤ mixed G j (fun T z => g T z ^ 2) := by
    rw [product_sum]
    exact sum_nonneg fun _ _ => mul_nonneg (div_nonneg
      (prod_nonneg fun _ _ => G.μ_nonneg ..) (by positivity)) (sq_nonneg _)
  have hvf := mixed_var G ht hj f hf
  have hn : 0 ≤ mixed G j (fun T z => (f T z - mixed G j f)^2) := by
    rw [product_sum]
    exact sum_nonneg fun _ _ => mul_nonneg (div_nonneg
      (prod_nonneg fun _ _ => G.μ_nonneg ..) (by positivity)) (sq_nonneg _)
  exact h.trans (mul_le_mul hvf hv' hg (hn.trans hvf))

end MIPStar.GapFormal.Signal
