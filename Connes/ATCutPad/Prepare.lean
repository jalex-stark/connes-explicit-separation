module

public import Connes.ATCutPad.Energy
public import Connes.ATCutPad.Regular
public import Connes.HighClip.Prepare

@[expose] public section
/-! Transport a recovered algebra using the new clipped-modulus argument. -/
namespace MIPStar.Connes.ATCutPad

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

open HighClip (Fits clipped_energy clip saturate proj covers small)
variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    {T : Matrix (Fin m) (Fin d) ℂ} {u e g : ℝ}

theorem prepare [NeZero d] [NeZero h] (hp : Admissible p) (f : Fits p g e u)
    (H : Recovered p d W) (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d U W T ≤ (e/2)^2)
    (ht : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺).re ≤ g) :
    ∃ Z : Matrix (Fin H.N) (Fin (size d)) ℂ, IsStarProjection (Zᴴ*Z) ∧ Z*Zᴴ ∈ H.D ∧
      matrixTraceReal (size d) (1-Zᴴ*Z) ≤ (1/2)^28 + p.lost + p.rounding ∧
      Real.sqrt (matrixIntertwiningEnergy (size d) (fun j => pad d (U j)) W (H.Lᴴ*Z)) +
      rectHSNorm (size d) (Z-H.L*(H.Lᴴ*Z)) ≤ p.move := by
  have hg : matrixIntertwiningEnergy d U W (clip T) ≤ (8*e)^2 :=
    (clipped_energy d U W T).trans (by linarith only [hi])
  obtain ⟨Z,hz,hd,hlo,hl,B,hb,hB,hq⟩ := project H (proj T) (saturate T) hp (small T) (by positivity) hg f.pos f.charge f.round
  refine ⟨Z,hz,hd,?_,(motion H (small T) (by positivity) hg hb hB hq hl).trans f.move⟩
  apply (shrink_trace (matrixTraceReal_nonneg d hz.one_sub.nonneg)).trans
  rw [matrixTraceReal_sub,matrixTraceReal_mul_comm d Zᴴ Z]
  have hn : 0 ≤ p.rounding := (sq_nonneg _).trans f.round
  linarith only [hlo,covers T,ht,f.lost,trace_pad d,hn]

theorem transfer [NeZero d] [NeZero h] (hp : Admissible p) (hf : 2 ≤ p.factor)
    (f : Fits p g e u) {V : Fin (h+h) → UnitaryMatrix m} (H : Recovered p d V)
    (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d (Fin.append U U) V T ≤ (e/2)^2)
    (ht : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺).re ≤ g) :
    ∃ A, Regular p (fun j => pad d (U j)) A := by
  obtain ⟨Z,hz,hd,hc,hj⟩ := prepare hp f H he hi ht
  rw [←pad_append] at hj
  have hy := H.small.adj.mul (Move.small_pi hz)
  exact ⟨_,regular hp (scaled hp H) hf hy hz hd hc hj⟩

end
end MIPStar.Connes.ATCutPad
