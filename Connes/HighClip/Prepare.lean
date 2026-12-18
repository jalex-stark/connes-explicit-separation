module

public import Connes.HighClip.Energy

@[expose] public section
/-! Transport a recovered algebra using the new clipped-modulus argument. -/
namespace MIPStar.Connes.HighClip

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open LiftCut (regular)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m n d h : ℕ}

open Relax (size pad)
variable {p : Profile} {W : Fin h → UnitaryMatrix m} {U : Fin h → UnitaryMatrix d}
    {T : Matrix (Fin m) (Fin d) ℂ} {u e g : ℝ}

/-- All tolerances are in normalized root units except rank and trace. -/
structure Fits (p : Profile) (g e u : ℝ) : Prop where
  pos : 0 < u
  charge : LiftCut.charge p (8*e) ≤ u
  round : (16/15*u)^2 ≤ p.rounding
  move : 16/15*(p.error + 8*e) + 16/5*u ≤ p.move
  lost : 256/127*g + 16*u ≤ p.lost

theorem prepare [NeZero d] [NeZero h] (hp : Direct.Admissible p) (f : Fits p g e u)
    (H : Recovered p d W) (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d U W T ≤ (e/2)^2)
    (ht : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺).re ≤ g) :
    ∃ Z : Matrix (Fin H.N) (Fin (size d)) ℂ, IsStarProjection (Zᴴ*Z) ∧ Z*Zᴴ ∈ H.D ∧
      matrixTraceReal (size d) (1-Zᴴ*Z) ≤ (1/2)^43 + p.lost + p.rounding ∧
      Real.sqrt (matrixIntertwiningEnergy (size d) (fun j => pad d (U j)) W (H.Lᴴ*Z)) +
      rectHSNorm (size d) (Z-H.L*(H.Lᴴ*Z)) ≤ p.move := by
  have hg : matrixIntertwiningEnergy d U W (clip T) ≤ (8*e)^2 :=
    (clipped_energy d U W T).trans (by linarith only [hi])
  obtain ⟨Z,hz,hd,hlo,hl,B,hb,hB,hq⟩ := project H (proj T) (saturate T) hp (small T) (by positivity) hg f.pos f.charge f.round
  refine ⟨Z,hz,hd,?_,(motion H (small T) (by positivity) hg hb hB hq hl).trans f.move⟩
  apply (Relax.shrink_trace (matrixTraceReal_nonneg d hz.one_sub.nonneg)).trans
  rw [matrixTraceReal_sub,matrixTraceReal_mul_comm d Zᴴ Z]
  have hn : 0 ≤ p.rounding := (sq_nonneg _).trans f.round
  linarith only [hlo,covers T,ht,f.lost,Relax.trace_pad d,hn]

theorem transfer [NeZero d] [NeZero h] (hp : Direct.Admissible p) (hf : 2 ≤ p.factor)
    (f : Fits p g e u) {V : Fin (h+h) → UnitaryMatrix m} (H : Recovered p d V)
    (he : 0 ≤ e) (hi : matrixIntertwiningEnergy d (Fin.append U U) V T ≤ (e/2)^2)
    (ht : (normalizedTrace ((1/2:ℝ) • (1:CMatrix d) - Tᴴ*T)⁺).re ≤ g) :
    ∃ A, Regular p (fun j => pad d (U j)) A := by
  obtain ⟨Z,hz,hd,hc,hj⟩ := prepare hp f H he hi ht
  rw [←Relax.pad_append] at hj
  have hy := H.small.adj.mul (Move.small_pi hz)
  exact ⟨_,regular hp (H.scaled hp) hf hy hz hd hc hj⟩

end
end MIPStar.Connes.HighClip
