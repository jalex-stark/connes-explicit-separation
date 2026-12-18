module

public import Connes.Block.Main

@[expose] public section
/-!
# A comparison with direct tests of signed conjugation

This version of Block.normalize_sqrt takes one inclusion-error estimate
for each signed conjugation. It does not approximate the two factors
separately. The forward bound may depend on the index.
-/
namespace MIPStar.Connes.Direct

open Matrix Microstate ConnesALT ConnesRound Block
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d : ℕ} [NeZero d] {ι : Type} {A B : Alg d}

def Signed (A B : Alg d) (v : unitary (M d)) (r : ℝ) : Prop :=
  ∀ w : unitary (M d), w.val ∈ B → ∀ x : unitary (M d), x.val ∈ A →
    ∃ b ∈ A, q (conjBy w.val (conjBy v.val x.val) - b) ≤ r^2

theorem signed_bound (Q : Resolution B) (F : Frame A) (v : unitary (M d)) {r : ℝ}
    (hc : ∀ b ∈ B, v.val*b = b*v.val) (h : Signed A B v r) :
    SignedBound Q F v.val r := by
  refine ⟨⟨v.prop,fun k => hc _ (Q.mem k)⟩,fun s => F.D_le ?_⟩
  intro x hx
  have hu := signed_unit Q s
  obtain ⟨b,hb,hq⟩ := h ⟨_,hu.2⟩ hu.1 ⟨x,hx.2⟩ hx.1
  refine (err_best hb _ _).trans ?_
  rw [hc _ hu.1,conjBy_comp]
  exact hq

theorem normalize (A B : Alg d) (U : ι → unitary (M d)) {r : ι → ℝ} {η γ : ℝ}
    (he : 0 ≤ η)
    (hc : ∀ i, ∀ b ∈ B, (U i).val * b = b * (U i).val)
    (hA : ∀ i, Signed A B (U i) (r i))
    (hB : ∀ v : unitary (M d), v.val ∈ B → ∃ a ∈ A, q (v.val - a) ≤ η^2)
    (hY : ∀ y : M d, ‖y‖ ≤ 1 → (∀ i, q (bracket (U i).val y) ≤ 12*(r i)^2) →
      ∃ b ∈ B, q (y-b) ≤ γ^2)
    (i : ι) (a : M d) (ha : a ∈ A) (han : ‖a‖ ≤ 1) :
    ∃ b ∈ A, ‖b‖ ≤ 1 ∧ q ((U i).valᴴ * a * (U i).val - b) ≤
      (2 * Real.sqrt (4 * (r i)^2 + 2 * (12 * (2*η)^2 + γ^2)) + 2*η)^2 := by
  obtain ⟨F⟩ := exists_frame A
  obtain ⟨W⟩ := weights F
  obtain ⟨Q,hQ⟩ := central_resolution B
  obtain ⟨c,hc0⟩ := centered Q W
  let x := fun k => H W (c k)
  have hn : Block.Near B A η := fun v hv => hB ⟨v,hv.2⟩ hv.1
  have hu (j : ι) := signed_bound Q F (U j) (hc j) (hA j)
  have hs (j : ι) : q (bracket (U j).val (pinch Q x)) ≤ 12*(r j)^2 :=
    (pinch_gradient Q (hu j).preserves x).trans ((hu j).gradient W c)
  have hx (k) : ‖x k‖ ≤ 1 := H_norm W _
  have hm : ∑ k, q (x k * Q.p k) ≤ 12 * (2*η)^2 + γ^2 :=
    second_moment Q hQ x hx (fun _ => H_adj _ _) hc0
      (fun _ hv => (signed_B Q F hn he hv).gradient W c)
      (hY _ (pinch_norm Q x hx) hs)
  obtain ⟨s,hs'⟩ := (hu i).reverse W c
  exact remove_sign F hn he (U i).prop (signed_unit Q s)
    (hs'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (by norm_num)))) ha han

end
end MIPStar.Connes.Direct
