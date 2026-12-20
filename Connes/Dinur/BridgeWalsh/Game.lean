import Connes.Dinur.BridgeWalsh.Code
import Connes.Dinur.BridgeHybrid.Group
import Connes.Dinur.BridgeJoin.Unit
import LeanMipstar.Game.Basic

/-! The old-game bound follows from its ordinary finite tensor value. The
simulating POVMs sample hidden question parts privately, act by a local
unitary, and finally apply the local outcome measurement. -/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeWalsh
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin MIPStar.Connes.Dinur.BridgePath
open Matrix Finset
open scoped MatrixOrder Kronecker ComplexOrder
set_option maxHeartbeats 800000

variable {A B U X Y ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] [Fintype U] [Fintype X] [Fintype Y]

def measure (C : Code U X) (P : Projectors A ι) (L : U → Op ι)
    (hl : ∀ s, (L s)ᴴ * L s = 1) (x : X) : POVM A ι where
  E a := mix (C.weight x) (fun s => (L s)ᴴ * P.E a * L s)
  posSemidef a := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact sum_nonneg fun s _ => smul_nonneg (C.nn _ _)
      ((P.pos a).posSemidef.conjTranspose_mul_mul_same (L s)).nonneg
  sum_eq_one := by
    unfold mix
    rw [sum_comm]
    simp_rw [← Finset.smul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, P.sum, Matrix.mul_one, hl]
    rw [← Finset.sum_smul, C.total, one_smul]

def score (v : ι × κ → ℂ) (P : POVM A ι) (Q : POVM B κ) (win : A → B → Bool) : ℝ :=
  ∑ a, ∑ b, if win a b then pair v (P.E a) (Q.E b) else 0

lemma score_simulation (C : Code U X) (D : Code U Y) (x : X) (y : Y)
    (v : ι × κ → ℂ) (P : Projectors A ι) (Q : Projectors B κ) (W : A → B → Bool)
    (L : U → Op ι) (R : U → Op κ)
    (hl : ∀ s, (L s)ᴴ * L s = 1) (hr : ∀ t, (R t)ᴴ * R t = 1) :
    score v (measure C P L hl x) (measure D Q R hr y) W =
      ∑ s, C.weight x s * ∑ t, D.weight y t * event ((L s ⊗ₖ R t) *ᵥ v) P Q W := by
  let F (s t : U) (a : A) (b : B) : ℝ :=
    if W a b then pair ((L s ⊗ₖ R t) *ᵥ v) (P.E a) (Q.E b) else 0
  calc
    _ = ∑ a, ∑ b, ∑ s, ∑ t, C.weight x s * (D.weight y t * F s t a b) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      cases he : W a b <;>
        simp only [he, F, measure, pair_mix_l, pair_mix_r, pair_factor,
          Finset.mul_sum, Bool.false_eq_true, if_false, if_true, mul_zero, sum_const_zero]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ = _ := by
      rw [← sum_swap_pairs]
      simp only [event, F, Finset.mul_sum]

lemma score_scale (r : ℝ) (v : ι × κ → ℂ) (P : POVM A ι) (Q : POVM B κ) (W : A → B → Bool) :
    score (r • v) P Q W = r ^ 2 * score v P Q W := by
  simp only [score, pair_scale, Finset.mul_sum, mul_ite, mul_zero]

lemma game_score_le (G : Game X Y A B) {v : ℝ} (hval : G.qValue ≤ v)
    (ψ : ι × κ → ℂ) (P : X → POVM A ι) (Q : Y → POVM B κ) :
    (∑ x, ∑ y, G.μ x y * score ψ (P x) (Q y) (G.V x y)) ≤ v * BridgeJoin.sq ψ := by
  rcases (sq_nonnegative ψ).eq_or_lt with hz | hp
  · have hψ : ψ = 0 := dotProduct_star_self_eq_zero.mp (by rw [dot_sq, ← hz, Complex.ofReal_zero])
    simp [hψ, score, pair, BridgeJoin.sq]
  let r := (Real.sqrt (BridgeJoin.sq ψ))⁻¹
  have hrs : r ^ 2 * BridgeJoin.sq ψ = 1 := by
    rw [show r = _ from rfl, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  let S : QStrategy X Y A B ι κ :=
    ⟨r • ψ, by rw [dot_sq, sq_scale, hrs, Complex.ofReal_one], P, Q⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ((G.le_qValue S).trans hval) hp.le)
  change _ = (∑ x, ∑ y, G.μ x y * score (r • ψ) (P x) (Q y) (G.V x y)) * BridgeJoin.sq ψ
  simp only [score_scale, Finset.sum_mul]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
    rw [mul_assoc, mul_right_comm (r^2), hrs, one_mul]

/-- Arbitrary independent uniform question recodings and local output readouts. -/
theorem game_uniform (G : Game X Y A B) {v : ℝ} (hval : G.qValue ≤ v)
    (hμ : ∀ x y, G.μ x y = unif x * unif y) (C : Code U X) (D : Code U Y) :
    UniformBound ι κ (fun s t => G.V (C.read s) (D.read t)) v := by
  intro ψ P Q L R hl hr
  have h := game_score_le G hval ψ (measure C P L hl) (measure D Q R hr)
  simp_rw [hμ, score_simulation] at h
  rw [C.independent D (fun x y s t => event ((L s ⊗ₖ R t) *ᵥ ψ) P Q (G.V x y))] at h
  exact h

theorem UniformBound.answers {A' B' : Type} [Fintype A'] [Fintype B']
    {W : U → U → A → B → Bool} {v : ℝ}
    (h : UniformBound ι κ W v) (f : A' → A) (g : B' → B) :
    UniformBound ι κ (fun s t a b => W s t (f a) (g b)) v := by
  classical
  intro ψ P Q L R hl hr
  have hs := h ψ (BridgeHybrid.group P f) (BridgeHybrid.group Q g) L R hl hr
  simp only [BridgeHybrid.event_group] at hs
  exact hs

#print axioms game_score_le
#print axioms game_uniform
#print axioms UniformBound.answers
end MIPStar.Connes.Dinur.BridgeWalsh
