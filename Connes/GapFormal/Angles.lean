import Connes.GapFormal.Games
import Connes.Dinur.BridgeJoin.Game

/-! Dinur/paper/power.tex, thm:rate, eq:unsq. A sum of squares proves the
two-event angle comparison for every weight, directly on unnormalized arrays. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 800000

variable {ι κ X Y A B : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B]

/-- Real-coordinate expansion of the squared norm used by the game bridge (thm:rate). -/
lemma sq_coords (z : ι → ℂ) : BridgeJoin.sq z = ∑ i, ((z i).re ^ 2 + (z i).im ^ 2) := by
  simp only [BridgeJoin.sq, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  exact sum_congr rfl fun _ _ => by ring

/-- Express the squared norm of a scaled difference by three squared norms (thm:rate). -/
private lemma sq_combo (z v : ι → ℂ) (c d : ℝ) :
    BridgeJoin.sq (c • z - d • v) = (c^2 - c*d) * BridgeJoin.sq z +
      (d^2 - c*d) * BridgeJoin.sq v + c*d * BridgeJoin.sq (z-v) := by
  simp only [sq_coords, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

variable [DecidableEq ι] [DecidableEq κ]

/-- The same polarization identity holds for the event mass (thm:rate). -/
private lemma event_combo (z v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ)
    (V : A → B → Bool) (c d : ℝ) :
    event (c • z - d • v) P Q V =
    (c^2-c*d) * event z P Q V + (d^2-c*d) * event v P Q V + c*d * event (z-v) P Q V := by
  obtain ⟨D, hD⟩ := event_factor P Q V
  simp only [hD, Matrix.mulVec_sub, Matrix.mulVec_smul, sq_combo]

/-- In place of taking angles, split into the event and its complement. This inequality can be
added over every cell and branch before normalizing or choosing the weight a (thm:rate). -/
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

/-- Expected rejection mass of the local measurements on a common vector (thm:rate). -/
def loss (P : X → Projectors A ι) (Q : Y → Projectors B κ) (v : ι × κ → ℂ) :=
  avg G (fun x y => event v (P x) (Q y) (reject G x y))

/-- Lower bound on the loss of a constant, possibly zero vector using Game.qValue (thm:rate). -/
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

#print axioms angle_cell
#print axioms common_loss
end MIPStar.GapFormal
