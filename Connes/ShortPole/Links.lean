import Connes.MatrixSupport.Rectangles
import Connes.ShortPole.Product

/-!
# Classification at the shorter mixing time

On the retained vertices, use the high relation on the first power.
For two links with common source the product has strictly less than
half its mass in energy. A rectangle without a high direction has at
least half its mass in energy.
-/
namespace MIPStar.Connes.ShortPole
open MIPStar.Connes.MatrixSupport

open AltPort Bands
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

def Band (t : Frame m I) (i j : I) (r : ℝ) : Prop :=
  ∀ (b : ℝ) (X : CMatrix m), X ≠ 0 → t.E i * X = X → X * t.E j = X →
    t.F X = (b:ℂ) • X → |b| ≤ 1/2 ∨ (1-8/9*r ≤ b ∧ b ≤ 1)

abbrev High (t : Frame m I) (i j : I) : Prop :=
  matrixRectangleHasHighEigenvalue t.F.toLinearMap (t.E i) (t.E j) (8/9*(1/32))

variable {t : Frame m I} {i j k : I} {r s : ℝ}

theorem reflexive (t : Frame m I) (i : I) : High t i i :=
  matrixRectangleHasHighEigenvalue_refl _ _ (t.projection i) (t.nonzero i) (t.fixes i)
    _ (by norm_num)

theorem High.symm (u : High t i j) : High t j i :=
  matrixUCP_high_rectangle_symm t.F _ _ (t.projection _) (t.projection _) _ u

theorem High.link (u : High t i j) (hb : Band t i j r) (h₀ : 0 ≤ r) (hs : r ≤ 1/32) :
    Nonempty (Link t i j r) := by
  obtain ⟨b,X,hx,hl,hr,he,hh⟩ := u
  have hi : 1-8/9*r ≤ b := by
    rcases hb b X hx hl hr he with h|h
    · linarith only [hh,(abs_le.mp h).2]
    exact h.1
  obtain ⟨Y,_,hyl,hyr,hym,hye⟩ := exists_matrixRectangle_rescaled_eigenvector
    t.F.toLinearMap _ _ X hx hl hr b _ (t.scale_pos i j) he
  obtain ⟨v,_⟩ := completion hyl hyr hym hye hi h₀ hs
  exact ⟨v⟩

theorem Link.shared (u : Link t i j r) (v : Link t k j s)
    (hr : r ≤ 1/32) (hs : s ≤ 1/32) :
    (1-2*(r+s))*mass (t.E j) ≤ hsNorm (u.U * star v.U)^2 := by
  have h := overlap u.source v.source (t.projection _) u.initial v.initial
  rw [gram_product]
  linarith only [u.first hr,v.first hs,h]

theorem Link.bound (u : Link t i j r) (v : Link t k j s)
    (hr₀ : 0 ≤ r) (hs₀ : 0 ≤ s) (hr : r ≤ 1/32) (hs : s ≤ 1/32) :
    matrixChannelEnergy t.F.toLinearMap (u.U * star v.U) ≤
      32/5*(r+s)*mass (t.E j) := by
  have h := product t u.U (star v.U) u.norm (by rw [matrixOpNorm_star]; exact v.norm)
  rw [matrixChannelEnergy_star] at h
  have hu := mul_le_mul_of_nonneg_left u.small hr₀
  have hv := mul_le_mul_of_nonneg_left v.small hs₀
  linarith only [h,u.scaled hr₀ hr,v.scaled hs₀ hs,hu,hv]

theorem low {r : ℝ} (hb : Band t i j r) (hs : r ≤ 1/32) (hn : ¬ High t i j) :
    ‖matrixRectangleHilbertMap t.F.toLinearMap (t.E i) (t.E j) (t.invariant i j)‖ ≤ 1/2 := by
  obtain ⟨B,b,hb'⟩ := exists_matrixRectangle_orthonormal_eigenbasis t.F t.one t.trace
    (t.E i) (t.E j) (t.invariant i j) t.pair
  apply symmetric_eigenbasis_norm_le B _
    (matrixRectangleHilbertMap_isSymmetric _ _ _ _ t.pair) b _ _ (by norm_num)
  · intro k
    let X := (finiteMatrixHilbertEquiv m).symm (B k).val
    have hx : X ≠ 0 := by
      intro hz
      apply B.orthonormal.ne_zero k
      apply Subtype.ext
      apply (finiteMatrixHilbertEquiv m).symm.injective
      exact hz
    have hl : t.E i * X = X := (B k).property.1
    have hr : X * t.E j = X := (B k).property.2
    rcases hb _ _ hx hl hr (hb' k).2 with h|h
    · exact h
    exact (hn ⟨_,X,hx,hl,hr,(hb' k).2,by linarith only [h.1,hs]⟩).elim
  intro k
  apply Subtype.ext
  apply (finiteMatrixHilbertEquiv m).symm.injective
  exact (hb' k).2

theorem find_high (hb : Band t i j r) (hs : r ≤ 1/32) (X : CMatrix m)
    (hl : t.E i * X = X) (hr : X * t.E j = X)
    (he : matrixChannelEnergy t.F.toLinearMap X < 1/2 * hsNorm X^2) :
    High t i j := by
  by_contra hn
  have h := matrixRectangleHilbertMap_bound _ _ _ _ _ (low hb hs hn) X hl hr
  have hh := (le_abs_self _).trans ((abs_normalizedTrace_pairing_re_le X (t.F.toLinearMap X)).trans
    (mul_le_mul_of_nonneg_left h (hsNorm_nonneg _)))
  rw [matrixChannelEnergy] at he
  linarith only [hh,he]

theorem trans (u : High t i j) (v : High t j k) (hb : Band t i j r)
    (hc : Band t k j s) {a : ℝ} (ha : Band t i k a)
    (hr₀ : 0 ≤ r) (hs₀ : 0 ≤ s) (hr : r ≤ 1/32) (hs : s ≤ 1/32) (ha' : a ≤ 1/32) :
    High t i k := by
  obtain ⟨p⟩ := u.link hb hr₀ hr
  obtain ⟨q⟩ := v.symm.link hc hs₀ hs
  have hq : star q.U * t.E k = star q.U := by
    simpa only [star_mul,(t.projection k).isSelfAdjoint.star_eq] using congrArg star q.left
  apply find_high ha ha' (p.U*star q.U) (by rw [← mul_assoc,p.left]) (by rw [mul_assoc,hq])
  have hm := t.pos j
  have h := mul_le_mul_of_nonneg_right (add_le_add hr hs) hm.le
  linarith only [hm,h,p.bound q hr₀ hs₀ hr hs,p.shared q hr hs]

end
end MIPStar.Connes.ShortPole
