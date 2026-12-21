import Connes.Block.Main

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

end
end MIPStar.Connes.Direct
