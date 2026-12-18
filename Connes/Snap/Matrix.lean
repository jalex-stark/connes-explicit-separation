import Connes.MatrixSupport.Rectangles
import Connes.ShortLine.Matrix
import Connes.Snap.Line

/-!
# A local estimate for the input itself

Adapt the orthonormal eigenbasis setup in ShortLine.Matrix, based on
Gao–Yu–Zhi Analysis/MatrixALTHighSpectralBounds
(714041680d5a7125d0f475d63241e433fce65713). No power comparison is needed.
-/
namespace MIPStar.Connes.Snap
open MIPStar.Connes.MatrixSupport
open AltPort ShortPole
open ShortLine (dirichlet)
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section
variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]
variable {t : Frame m I} {i j : I} {a r : ℝ} {W : CMatrix m}

set_option maxHeartbeats 600000 in
theorem line (hb : Band t i j a) (ha : a ≤ 1/32) (hr : 0 ≤ r)
    (hl : t.E i * W = W) (ht : W * t.E j = W) (hne : W ≠ 0 ↔ High t i j)
    (hs : matrixChannelEnergy t.F.toLinearMap W ≤ 15/2*r*hsNorm W^2)
    (Y : CMatrix m) (h₁ : t.E i * Y = Y) (h₂ : Y * t.E j = Y) :
    hsNorm (Y - matrixSubmoduleTraceProjection (ℂ ∙ W) Y)^2 ≤
      8*matrixChannelEnergy t.F.toLinearMap Y + 20*r*hsNorm Y^2 := by
  obtain ⟨B,b,h⟩ := exists_matrixRectangle_orthonormal_eigenbasis t.F t.one t.trace
    (t.E i) (t.E j) (t.invariant i j) t.pair
  let X := fun k => (finiteMatrixHilbertEquiv m).symm (B k).val
  have hx k : X k ≠ 0 := by
    intro hz
    apply B.orthonormal.ne_zero k
    apply Subtype.ext
    apply (finiteMatrixHilbertEquiv m).symm.injective
    exact hz
  have hxl k : t.E i * X k = X k := (B k).property.1
  have hxr k : X k * t.E j = X k := (B k).property.2
  have hband k := hb (b k) (X k) (hx k) (hxl k) (hxr k) (h k).2
  have hu : ∀ k l, 1-8/9*a ≤ b k → 1-8/9*a ≤ b l → k = l := by
    intro k l hk hl'
    by_contra hkl
    have hd := distinct (hx k) (hx l) (hxl k) (hxr k) (hxl l) (hxr l) (h k).2 (h l).2
      (by linarith only [hk,ha]) (by linarith only [hl',ha])
    apply hd
    change inner ℂ (B k) (B l) = 0
    exact B.inner_eq_zero hkl
  let T := matrixRectangleHilbertMap t.F.toLinearMap (t.E i) (t.E j) (t.invariant i j)
  have hT : T.toLinearMap.IsSymmetric :=
    matrixRectangleHilbertMap_isSymmetric _ _ _ _ t.pair
  have he k : T (B k) = (b k:ℂ) • B k := by
    apply Subtype.ext
    apply (finiteMatrixHilbertEquiv m).symm.injective
    exact (h k).2
  let y := matrixRectangleVector (t.E i) (t.E j) Y h₁ h₂
  let P := matrixRectangleLineProjection (t.E i) (t.E j) W hl ht
  have hh : ‖y-P y‖^2 ≤ 8*dirichlet T y + 20*r*‖y‖^2 := by
    by_cases hw : W = 0
    · unfold P
      rw [matrixRectangleLineProjection_eq_zero _ _ _ hl ht hw,ContinuousLinearMap.zero_apply,sub_zero]
      apply small _ hr
      apply symmetric_eigenbasis_norm_le B T hT b he _ (by norm_num)
      intro k
      exact (hband k).resolve_right fun hh => hne.mpr
        ⟨b k,X k,hx k,hxl k,hxr k,(h k).2,by linarith only [ha,hh.1]⟩ hw
    exact select B b hT he hr ha hband hu (ShortLine.large (hne.mp hw))
      (matrixRectangleVector_ne_zero _ _ W hl ht hw) (by
        unfold dirichlet
        rw [matrixRectangleVector_norm]
        exact hs) y
  have e : dirichlet T y = matrixChannelEnergy t.F.toLinearMap Y := by
    unfold dirichlet y
    rw [matrixRectangleVector_norm]
    rfl
  rw [e] at hh
  change ‖finiteMatrixHilbertEquiv m (Y - (finiteMatrixHilbertEquiv m).symm
    ((matrixRectangleLineProjection _ _ W hl ht) (matrixRectangleVector _ _ Y h₁ h₂)).val)‖^2 ≤
      8*matrixChannelEnergy t.F.toLinearMap Y + 20*r*‖finiteMatrixHilbertEquiv m Y‖^2 at hh
  rw [matrixRectangleLineProjection_apply_matrix,finiteMatrixHilbert_norm,
    finiteMatrixHilbert_norm] at hh
  exact hh

end
end MIPStar.Connes.Snap
