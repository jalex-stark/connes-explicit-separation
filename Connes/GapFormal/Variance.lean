import Connes.Dinur.BridgeJoin.Game
import Connes.GapFormal.Average

/-! Dinur/paper/power.tex, thm:rate, eq:unsq. A sum of squares proves the
two-event angle comparison for every weight, directly on unnormalized arrays. -/
noncomputable section
namespace MIPStar.GapFormal

section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 800000

variable {ι κ X Y A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- Real-coordinate expansion of the squared norm used by the game bridge. -/
lemma sq_coords (z : ι → ℂ) : BridgeJoin.sq z = ∑ i, ((z i).re ^ 2 + (z i).im ^ 2) := by
  simp only [BridgeJoin.sq, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact sum_congr rfl fun _ _ => by ring

/-- Express the squared norm of a scaled difference by three squared norms. -/
private lemma sq_combo (z v : ι → ℂ) (c d : ℝ) :
    BridgeJoin.sq (c • z - d • v) = (c^2 - c*d) * BridgeJoin.sq z +
      (d^2 - c*d) * BridgeJoin.sq v + c*d * BridgeJoin.sq (z-v) := by
  simp only [sq_coords, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι] [DecidableEq κ]

/-- The same polarization identity holds for the event mass. -/
private lemma event_combo (z v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (V : A → B → Bool) (c d : ℝ) :
    event (c • z - d • v) P Q V =
    (c^2-c*d) * event z P Q V + (d^2-c*d) * event v P Q V + c*d * event (z-v) P Q V := by
  obtain ⟨D, hD⟩ := event_factor P Q V
  simp only [hD, Matrix.mulVec_sub, Matrix.mulVec_smul, sq_combo]

/-- In place of taking angles, split into the event and its complement. This inequality can be
added over every cell and branch before normalizing or choosing the weight a. -/
theorem angle_cell (z v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (V : A → B → Bool) {δ a : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (ha : 0 ≤ a) :
    a*(1-a) * (event v P Q V - δ * BridgeJoin.sq v) ≤
      (1 - (1-a)*δ) * ((1-a)*event z P Q V + a*BridgeJoin.sq (z-v) -
        a*(1-a)*δ*BridgeJoin.sq z) := by
  let c := 1 - (1-a)*δ
  have hc : 0 ≤ c := sub_nonneg.mpr (mul_le_one₀ (sub_le_self _ ha) hd hu)
  have he := event_nn (c • z - a • v) P Q V
  have hf := event_le (c • z - (1:ℝ) • v) P Q V
  rw [event_combo] at he
  rw [event_combo, sq_combo] at hf
  have hg := mul_nonneg (mul_nonneg (mul_nonneg hc (sq_nonneg (1-a))) hd) (event_nn z P Q V)
  have hi := mul_nonneg ha (sub_nonneg.mpr hf)
  dsimp [c] at he hg hi
  linarith only [he, hg, hi]

variable [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- Expected rejection mass of the local measurements on a common vector. -/
def loss (P : X → Projectors A ι) (Q : Y → Projectors B κ) (v : ι × κ → ℂ) :=
  avg G (fun x y => event v (P x) (Q y) (reject G x y))

/-- Lower bound on the loss of a constant, possibly zero vector using Game.qValue. -/
theorem common_loss (ht : G.total ≠ 0) {δ : ℝ} (hq : G.qValue ≤ 1 - δ)
    (P : X → Projectors A ι) (Q : Y → Projectors B κ) (v : ι × κ → ℂ) :
    δ * BridgeJoin.sq v ≤ loss G P Q v := by
  rcases (sq_nonnegative v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (G.μ_nonneg _ _) (event_nn _ _ _ _)
  let u := (Real.sqrt (BridgeJoin.sq v))⁻¹ • v
  have hsq : BridgeJoin.sq u = 1 := by
    unfold u
    rw [← pair_one, pair_scale, pair_one, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
  let S : QStrategy X Y A B ι κ :=
    ⟨u, by rw [dot_sq, hsq, Complex.ofReal_one], fun x => povm (P x), fun y => povm (Q y)⟩
  have h : δ ≤ 1 - G.winProb S.corr := by linarith only [(G.le_qValue S).trans hq]
  have e : loss G P Q u = 1 - G.winProb S.corr := by
    unfold loss avg reject
    simp only [complement, hsq, mul_sub, mul_one, sum_sub_distrib,
      G.sum_μ ht, Game.winProb]
    rfl
  rw [← e] at h
  have e' : loss G P Q u * BridgeJoin.sq v = loss G P Q v := by
    unfold loss avg u
    simp only [event_scale, inv_pow, Real.sq_sqrt hv.le, Finset.sum_mul]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    field_simp
  rw [← e']
  exact mul_le_mul_of_nonneg_right h hv.le

end

/-! Dinur/paper/power.tex, lem:expose. Variance on a possibly singular pair law.
A completed square avoids constructing conditional projections in the quotient
by zero-weight cells. -/
section
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
set_option maxHeartbeats 1000000

section
variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  {G : Game X Y A B} {ρ : ℝ}

/-- Bound twice the centered covariance by the sum of marginal second moments times ρ. -/
lemma cov_weak (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (f : X → ℝ) (g : Y → ℝ) (hf : avg G (fun x _ => f x) = 0)
    (hg : avg G (fun _ y => g y) = 0) :
    2 * avg G (fun x y => f x * g y) ≤
      ρ * (avg G (fun x _ => (f x)^2) + avg G (fun _ y => (g y)^2)) := by
  let a := avg G (fun x _ => f x ^ 2)
  let b := avg G (fun _ y => g y ^ 2)
  have ha : 0 ≤ a := avg_nn G fun _ _ => sq_nonneg _
  have hb : 0 ≤ b := avg_nn G fun _ _ => sq_nonneg _
  have hm : 2 * Real.sqrt a * Real.sqrt b ≤ a + b := by
    nlinarith only [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
  have h := (le_abs_self _).trans (mc f g hf hg)
  dsimp [a, b] at hm
  linarith only [h, mul_le_mul_of_nonneg_left hm hr]

/-- Control the centered second moment by the two local approximation errors. -/
lemma centered_variance (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (z : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) (hf : avg G (fun x _ => f x) = 0)
    (hg : avg G (fun _ y => g y) = 0) :
    (1-ρ)*avg G (fun x y => z x y ^ 2) ≤
      avg G (fun x y => (z x y - f x)^2) + avg G (fun x y => (z x y - g y)^2) := by
  have h := cov_weak mc hr f g hf hg
  have e : ∀ x y, (1+ρ)*((z x y - f x)^2 + (z x y - g y)^2 - (1-ρ)*z x y^2) =
      ((1+ρ)*z x y - f x - g y)^2 + (ρ*(f x^2 + g y^2) - 2*(f x*g y)) := by
    intro x y
    ring
  have he := congrArg (avg G) (funext fun x => funext (e x))
  rw [avg_scale, avg_sub, avg_add, avg_scale, avg_add, avg_sub, avg_scale, avg_scale,
    avg_add] at he
  have hn := avg_nn G (f := fun x y => ((1+ρ)*z x y - f x - g y)^2)
    fun _ _ => sq_nonneg _
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 1+ρ by linarith)
  linarith only [h, he, hn]

/-- Distance to constants is controlled by the distances to any two local arrays. -/
theorem scalar_variance (ht : G.total ≠ 0) (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (z : X → Y → ℝ) (f : X → ℝ) (g : Y → ℝ) :
    (1-ρ)*avg G (fun x y => (z x y - avg G z)^2) ≤
      avg G (fun x y => (z x y - f x)^2) + avg G (fun x y => (z x y - g y)^2) := by
  let u : X → Y → ℝ := fun x _ => f x
  let v : X → Y → ℝ := fun _ y => g y
  exact (centered_variance mc hr (fun x y => z x y - avg G z)
    (fun x => f x - avg G u) (fun y => g y - avg G v)
    (centered G ht u) (centered G ht v)).trans
    (add_le_add (center_difference G ht z u) (center_difference G ht z v))

variable {I : Type}

/-- The common vector for a branch. Real and imaginary coordinates use the same law. -/
def meanVec (G : Game X Y A B) (z : X → Y → I → ℂ) (i : I) : ℂ :=
  ⟨avg G (fun x y => (z x y i).re), avg G (fun x y => (z x y i).im)⟩

/-- The projection estimate in lem:expose extended to arbitrary finite complex arrays. -/
theorem variance [Fintype I] (ht : G.total ≠ 0) (mc : Correlation G ρ) (hr : 0 ≤ ρ)
    (z : X → Y → I → ℂ) (u : X → I → ℂ) (v : Y → I → ℂ) :
    (1-ρ)*avg G (fun x y => BridgeJoin.sq (z x y - meanVec G z)) ≤
      avg G (fun x y => BridgeJoin.sq (z x y - u x)) +
      avg G (fun x y => BridgeJoin.sq (z x y - v y)) := by
  simp only [sq_coords, Pi.sub_apply, Complex.sub_re, Complex.sub_im, meanVec,
    avg_sum, avg_add, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_add, add_add_add_comm (avg _ _) (avg _ _) (avg _ _) (avg _ _)]
  exact add_le_add (scalar_variance ht mc hr (fun x y => (z x y i).re)
    (fun x => (u x i).re) (fun y => (v y i).re))
    (scalar_variance ht mc hr (fun x y => (z x y i).im)
    (fun x => (u x i).im) (fun y => (v y i).im))

end

/-! Dinur/paper/power.tex, lem:expose and thm:rate. Add a linear inequality over branches
instead of explicitly normalizing the two orthogonal sums. -/
section
variable {X Y A B U V : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {G : Game X Y A B} {ρ δ a : ℝ}

/-- Average the weighted angle bound before summing over branches. -/
lemma angle_avg (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ)
    (hd : 0 ≤ δ) (ha : 0 < a) (hb : a ≤ 1)
    (P : X → Projectors A U) (Q : Y → Projectors B V)
    (z : X → Y → U × V → ℂ) (v : U × V → ℂ) :
    a*(1-a)*δ * avg G (fun x y => BridgeJoin.sq (z x y)) ≤
    (1-a) * avg G (fun x y => event (z x y) (P x) (Q y) (reject G x y)) +
    a * avg G (fun x y => BridgeJoin.sq (z x y - v)) := by
  have hu : δ ≤ 1 := by linarith only [G.qValue_nonneg, hq]
  have hc : 0 < 1 - (1-a)*δ := by
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hu)]
  have hl := mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hb))
    (sub_nonneg.mpr (common_loss G ht hq P Q v))
  have h := avg_mono G fun x y =>
    angle_cell (z x y) v (P x) (Q y) (reject G x y) hd hu ha.le
  rw [avg_scale, avg_sub, avg_const G ht, avg_scale G (1-(1-a)*δ),
    avg_sub, avg_add, avg_scale, avg_scale, avg_scale] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hl.trans h) hc)

/-- The weighted form of the one-coordinate inequality. On summing over flags the last two costs
telescope. Choosing a after summation recovers the unsquared estimate. -/
theorem transfer (ht : G.total ≠ 0) (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ)
    (mc : Correlation G ρ) (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (P : X → Projectors A U) (Q : Y → Projectors B V)
    (z : X → Y → U × V → ℂ) (u : X → U × V → ℂ) (v : Y → U × V → ℂ) :
    (1-ρ)*(a*(1-a)*δ * avg G (fun x y => BridgeJoin.sq (z x y)) -
      (1-a) * avg G (fun x y => event (z x y) (P x) (Q y) (reject G x y))) ≤
    a * (avg G (fun x y => BridgeJoin.sq (z x y - v y)) +
      avg G (fun x y => BridgeJoin.sq (z x y - u x))) := by
  have h₁ := mul_le_mul_of_nonneg_left
    (angle_avg ht hq hd ha hb P Q z (meanVec G z)) (sub_nonneg.mpr hu.le)
  have h₂ := mul_le_mul_of_nonneg_left (variance ht mc hr z u v) ha.le
  linarith only [h₁, h₂]

end

end

end MIPStar.GapFormal
