module

public import Connes.Block.Replacement

@[expose] public section
/-! The finite two-algebra normalization theorem of NORMALIZATION.md (8).
No inclusion of B in A is assumed. All approximating output matrices are contractions
in the ambient operator norm. -/
namespace MIPStar.Connes.Block

open Matrix ConnesALT ConnesRound
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {ι : Type}

/-- A sharper mean-square estimate than (8), including the separate cost 2η on B.
The compressed and discarded parts share a single gradient budget. -/
theorem normalize_sqrt (A B : Alg d) (U : ι → unitary (M d)) {r η γ : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ η)
    (hc : ∀ i, ∀ b ∈ B, (U i).val * b = b * (U i).val)
    (hA : ∀ i, ∀ a ∈ A, ‖a‖ ≤ 1 → ∃ b ∈ A, q ((U i).val * a * (U i).valᴴ - b) ≤ r^2)
    (hB : ∀ v : unitary (M d), v.val ∈ B → ∃ a ∈ A, q (v.val - a) ≤ η^2)
    (hY : ∀ y : M d, ‖y‖ ≤ 1 → (∀ i, q (bracket (U i).val y) ≤ (4 * (r+2*η))^2) →
      ∃ b ∈ B, q (y-b) ≤ γ^2)
    (i : ι) (a : M d) (ha : a ∈ A) (han : ‖a‖ ≤ 1) :
    ∃ b ∈ A, ‖b‖ ≤ 1 ∧ q ((U i).valᴴ * a * (U i).val - b) ≤
      (2 * Real.sqrt (4 * (r+2*η)^2 + 2 * (12 * (2*η)^2 + γ^2)) + 2*η)^2 := by
  obtain ⟨F⟩ := exists_frame A
  obtain ⟨W⟩ := weights F
  obtain ⟨Q,hQ⟩ := central_resolution B
  obtain ⟨c,hc0⟩ := centered Q W
  let x := fun k => H W (c k)
  have hn : Near B A η := fun v hv => hB ⟨v,hv.2⟩ hv.1
  have hu (j : ι) := signed_U Q F hn hr he (U j).prop (hc j) (hA j)
  have hs (j : ι) : q (bracket (U j).val (pinch Q x)) ≤ (4 * (r+2*η))^2 := by
    have h := (pinch_gradient Q (hu j).preserves x).trans ((hu j).gradient W c)
    exact h.trans (by nlinarith only [sq_nonneg (r+2*η)])
  have hx (k) : ‖x k‖ ≤ 1 := H_norm W _
  have hm : ∑ k, q (x k * Q.p k) ≤ 12 * (2*η)^2 + γ^2 :=
    second_moment Q hQ x hx (fun _ => H_adj _ _) hc0
      (fun _ hv => (signed_B Q F hn he hv).gradient W c)
      (hY _ (pinch_norm Q x hx) hs)
  obtain ⟨s,hs'⟩ := (hu i).reverse W c
  exact remove_sign F hn he (U i).prop (signed_unit Q s)
    (hs'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))) ha han

theorem numeric {r η γ : ℝ} (hr : 0 ≤ r) (he : 0 ≤ η) (hg : 0 ≤ γ) :
    (2 * Real.sqrt (4 * (r+2*η)^2 + 2 * (12 * (2*η)^2 + γ^2)) + 2*η)^2 ≤
      (12 * (r+2*η) + 3*γ + 2*η)^2 := by
  have hs : Real.sqrt (4 * (r+2*η)^2 + 2 * (12 * (2*η)^2 + γ^2)) ≤
      6 * (r+2*η) + (3/2)*γ := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [sq_nonneg r,sq_nonneg η,sq_nonneg γ,
      mul_nonneg hr he,mul_nonneg hr hg,mul_nonneg he hg]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith only [hs])

/-- Equation (8), with the constants of the stated interface. -/
theorem normalize : Statement := by
  intro d _ ι A B U r η γ hr he hg hc hA hB hY i a ha han
  obtain ⟨b,hb,hbn,hq⟩ := normalize_sqrt A B U hr he hc hA hB hY i a ha han
  exact ⟨b,hb,hbn,hq.trans ((numeric hr he hg).trans
    ((sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)))⟩

#print axioms normalize_sqrt
#print axioms normalize
#print axioms correct

end
end MIPStar.Connes.Block
