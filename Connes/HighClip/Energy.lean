module

public import Connes.HighClip.Project

@[expose] public section
/-! Energy comparison after saturation, adapting LiftCut.Energy with
the new truncated inverse. -/
namespace MIPStar.Connes.HighClip
open LiftCut (shift scale_energy)
open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

open Relax (size inclusion pad widen_energy)
variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    (H : Recovered p d W) {X : Matrix (Fin m) (Fin d) ℂ} {u e : ℝ}

theorem projected_energy [NeZero h] (hx : Move.Small X)
    (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d U W X ≤ e^2)
    {Z : Matrix (Fin H.N) (Fin (size d)) ℂ} {B : CMatrix H.N} (hb : B ∈ H.D)
    (hB : matrixOpNorm B ≤ 1)
    (ht : rectHSNorm d (Z - ((16/15:ℝ) • (B*(H.L*X)))*(inclusion d)ᴴ) ≤ 32/15*u) :
    Real.sqrt (matrixIntertwiningEnergy d (fun j => pad d (U j)) W (H.Lᴴ*Z)) ≤
      16/15*(p.error+e)+32/15*u := by
  let A := H.Lᴴ*B*H.L
  have ha : Move.Small A := (H.small.adj.mul (Move.small_op hB)).mul H.small
  have q := Twins.energy_product d U W W (contract ha) (contract hx)
  have hv : Real.sqrt (matrixIntertwiningEnergy d U W (A*X)) ≤ p.error + e :=
    q.trans (add_le_add (H.energy B hb hB) (Real.sqrt_le_iff.mpr ⟨he,hi⟩))
  refine (shift _ _ _ _ (((16/15:ℝ) • (A*X))*(inclusion d)ᴴ)).trans (add_le_add ?_ ?_)
  · rw [widen_energy,scale_energy,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    exact mul_le_mul_of_nonneg_left hv (by norm_num)
  have hj := (H.small.adj.left (Y:=Z - ((16/15:ℝ) • (B*(H.L*X)))*(inclusion d)ᴴ) d).trans ht
  simpa only [A,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using hj

theorem motion [NeZero d] [NeZero h] (hx : Move.Small X)
    (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d U W X ≤ e^2)
    {Z : Matrix (Fin H.N) (Fin (size d)) ℂ} {B : CMatrix H.N} (hb : B ∈ H.D)
    (hB : matrixOpNorm B ≤ 1)
    (ht : rectHSNorm d (Z - ((16/15:ℝ) • (B*(H.L*X)))*(inclusion d)ᴴ) ≤ 32/15*u)
    (hl : rectHSNorm d (Z-H.L*(H.Lᴴ*Z)) ≤ 16/15*u) :
    Real.sqrt (matrixIntertwiningEnergy (size d) (fun j => pad d (U j)) W (H.Lᴴ*Z)) +
      rectHSNorm (size d) (Z-H.L*(H.Lᴴ*Z)) ≤ 16/15*(p.error+e)+16/5*u := by
  have hm := (Real.sqrt_le_sqrt (Relax.shrink_energy _ _ _)).trans
    (projected_energy H hx he hi hb hB ht)
  have hn : rectHSNorm (size d) (Z-H.L*(H.Lᴴ*Z)) ≤ 16/15*u := by
    rw [Move.scale_norm (d := d) (size d)]
    exact (mul_le_of_le_one_left (rectHSNorm_nonneg _ _) (Relax.scale_le d)).trans hl
  linarith only [hm,hn]

end
end MIPStar.Connes.HighClip
