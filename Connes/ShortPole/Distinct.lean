module

public import Connes.ShortPole.Links

@[expose] public section
/-!
# Distinct eigendirections

Normalize each eigenvector by the larger endpoint mass as in
Gao–Yu–Zhi Analysis/MatrixALTHighDirections, revision
714041680d5a7125d0f475d63241e433fce65713. The pairing obstruction
now applies to the short power. It suffices for uniqueness in an
orthonormal eigenbasis even when an eigenvalue is repeated.
-/
namespace MIPStar.Connes.ShortPole

open ThomGame.Analysis Bands
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

variable {t : Frame m I} {i j : I} {X Y : CMatrix m} {a b : ℝ}

theorem rescale (hx : X ≠ 0) (hl : t.E i*X = X) (hr : X*t.E j = X)
    (he : t.F X = (b:ℂ) • X) (hh : 1-8/9*(1/32) ≤ b) :
    ∃ (z : ℂ) (u : Link t i j (1/32)), hsNorm (z • X)^2 = t.scale i j ∧
      hsNorm (u.U - z • X)^2 ≤ 2*(1/32)*t.scale i j := by
  obtain ⟨c,_,hc⟩ := exists_matrixHS_positive_rescaling X hx _ (t.scale_pos i j)
  have h₁ : t.E i*((c:ℂ) • X) = (c:ℂ) • X := by rw [mul_smul_comm,hl]
  have h₂ : ((c:ℂ) • X)*t.E j = (c:ℂ) • X := by rw [smul_mul_assoc,hr]
  have h₃ : t.F ((c:ℂ) • X) = (b:ℂ) • ((c:ℂ) • X) := by rw [map_smul,he,smul_comm]
  obtain ⟨u,hu⟩ := completion h₁ h₂ hc h₃ hh (by norm_num) le_rfl
  exact ⟨c,u,hc,hu⟩

theorem distinct (hx : X ≠ 0) (hy : Y ≠ 0)
    (hxl : t.E i * X = X) (hxr : X * t.E j = X)
    (hyl : t.E i * Y = Y) (hyr : Y * t.E j = Y)
    (hxe : t.F X = (a:ℂ) • X) (hye : t.F Y = (b:ℂ) • Y)
    (ha : 1-8/9*(1/32) ≤ a) (hb : 1-8/9*(1/32) ≤ b) :
    normalizedTrace (star X * Y) ≠ 0 := by
  obtain ⟨c,u,hm,hu⟩ := rescale hx hxl hxr hxe ha
  obtain ⟨d,v,_,hv⟩ := rescale hy hyl hyr hye hb
  intro hz
  exact separated u v hm hu hv (by rw [normalizedTrace_pairing_smul,hz,mul_zero])

end
end MIPStar.Connes.ShortPole
