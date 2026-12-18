module

public import Connes.MatrixSupport.Frames
public import Connes.Remedy.Full
public import Connes.GyzInterface

/-! Half-rank estimates to a scalar gap on every nonzero corner.
Adapted from Gao–Yu–Zhi, ThomGame Analysis, MatrixCornerCheeger
revision 714041680d5a7125d0f475d63241e433fce65713. -/

@[expose] public section
namespace MIPStar.Connes.Remedy
open MIPStar.Connes.MatrixSupport

open AltPort Matrix
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {d h n : Nat} [NeZero d]

theorem corner (U : Fin h → UnitaryMatrix d)
    {P : CMatrix d} (hP : IsStarProjection P) (hPne : P ≠ 0)
    (hred : ∀ j, Commute P (U j).val) {g : ℝ} (hg : 0 ≤ g)
    (ht : ∀ p : CMatrix d, 0 ≤ p → P * p = p → 2 * p.rank ≤ P.rank →
      g * hsNorm p ^ 2 ≤ matrixCoordinateEnergy U p)
    (X : CMatrix d) (hleft : P * X = X) (hright : X * P = X) :
    g * hsNorm (X - (normalizedTrace X / normalizedTrace P) • P) ^ 2 ≤ matrixCoordinateEnergy U X := by
  classical
  have hnpos := matrixProjection_rank_pos hP hPne
  let : NeZero P.rank := ⟨ne_of_gt hnpos⟩
  obtain ⟨F, hFi, hFf⟩ := exists_matrixPartialIsometry_of_rank_eq
    (IsStarProjection.one (R := CMatrix P.rank)) hP (by simp)
  choose V hV using fun j => exists_matrixFrameReducingUnitary hP hFi hFf (U j) (hred j)
  have hscale : 0 < (P.rank : ℝ) / d := div_pos (Nat.cast_pos.mpr hnpos) (Nat.cast_pos.mpr (NeZero.pos d))
  have hcut (p : CMatrix P.rank) (hp : 0 ≤ p) (hr : 2 * p.rank ≤ P.rank) :
      g * hsNorm p ^ 2 ≤ matrixCoordinateEnergy V p := by
    have hl : (matrixFrameLift F p).rank ≤ p.rank :=
      (Matrix.rank_mul_le_left (F*p) Fᴴ).trans (Matrix.rank_mul_le_right F p)
    have hh := ht (matrixFrameLift F p)
      (Matrix.nonneg_iff_posSemidef.mpr ((Matrix.nonneg_iff_posSemidef.mp hp).mul_mul_conjTranspose_same F))
      (matrixFrameLift_support hFi hFf p).1 ((Nat.mul_le_mul_left _ hl).trans hr)
    rw [hsNorm_frameLift_sq hFi,
      matrixCoordinateEnergy_frameLift hFi hFf U V hred hV] at hh
    apply (mul_le_mul_iff_right₀ hscale).mp
    convert hh using 1
    ring
  let Y : CMatrix P.rank := Fᴴ * X * F
  have hY : matrixFrameLift F Y = X := by
    rw [matrixFrameLift_compression, hFf, hleft, hright]
  have htraceP : normalizedTrace P = (P.rank : ℂ) / d := by
    have ht := normalizedTrace_frameLift_scale hFi (1 : CMatrix P.rank)
    rwa [matrixFrameLift_one, hFf, normalizedTrace_one, mul_one] at ht
  have htraceX : normalizedTrace X = (P.rank : ℂ) / d * normalizedTrace Y :=
    (congrArg normalizedTrace hY).symm.trans (normalizedTrace_frameLift_scale hFi Y)
  have hratio : normalizedTrace X / normalizedTrace P = normalizedTrace Y := by
    rw [htraceX, htraceP]
    have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hn : (P.rank : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hnpos)
    field_simp
  have he : matrixFrameLift F (Y - normalizedTrace Y • 1) =
      X - (normalizedTrace X / normalizedTrace P) • P := by
    rw [matrixFrameLift_sub, matrixFrameLift_smul, matrixFrameLift_one, hFf, hY, hratio]
  have hh := mul_le_mul_of_nonneg_left (full V hg hcut Y) hscale.le
  rw [← he, hsNorm_frameLift_sq hFi, ← hY,
    matrixCoordinateEnergy_frameLift hFi hFf U V hred hV]
  convert hh using 1
  ring

noncomputable def HalfGap.partition
    {E : Fin n → CMatrix d} {v : Fin h → UnitaryMatrix d} {g : ℝ} (G : HalfGap E v g)
    (hg : 0 ≤ g) (hp : ∀ i, IsStarProjection (E i)) (ho : Pairwise (fun i j => E i * E j = 0))
    (ht : ∑ i, E i = 1) (hr : ∀ i j, Commute (E i) (v j).val) :
    MatrixScalarGapPartition v g :=
  ⟨n,E,hp,ho,ht,hr,fun i hi => corner v (hp i) hi (hr i) hg (G i)⟩

end MIPStar.Connes.Remedy
