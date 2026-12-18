module

public import Connes.Weighted.Interface
public import Connes.CrownTwirlBound

@[expose] public section
/-!
# The shear and rotation estimates with independent lamps

The Crown results about r,t only use the order of r and the three shear
laws. Setting both of the unrelated inputs equal to one supplies a Crown
tuple with exactly the same rotation and exactly the same six shears.
-/

namespace MIPStar.Connes.SixGap

open Crown ThomGame.Analysis Weighted ConnesSeven

noncomputable section

variable {d : ℕ} {B : Six d} {δ s : ℝ} {X : CMatrix d}

private def shearOnly (B : Six d) : Base d := ⟨1, B.r, B.t, 1⟩

private theorem shearOnly_inputs (g : B.Strong δ) : (shearOnly B).Inputs δ := by
  refine ⟨?_,g.cycle,?_,?_,?_,?_,?_,?_,?_,g.tp,g.up,g.qp,?_,?_,?_,?_,?_⟩ <;>
    simp only [Base.b, Base.c, Base.z, Base.d1, Base.e, shearOnly, ad, ck,
      one_pow, inv_one, one_mul, mul_one, mul_inv_cancel] <;>
    exact (Near.refl _).mono g.cycle.pos

/-- All eighteen unsigned relations on the six oriented roots. -/
theorem roots (g : B.Strong δ) : RootSOS.UnsignedLaws B.shears (512 * δ) :=
  (shearOnly_inputs g).shear_rows

/-- Displacement bounds on the rotation and the three positive shears. -/
def Other (B : Six d) (X : CMatrix d) (s : ℝ) :=
  disp B.r X ≤ s ∧ disp B.t X ≤ s ∧ disp B.u X ≤ s ∧ disp B.v X ≤ s

theorem averaged (g : B.Strong δ) (hx : matrixOpNorm X ≤ 1)
    (ht : disp B.t X ≤ s) (hu : disp B.u X ≤ s) (hv : disp B.v X ≤ s) :
    Other B (rotateMap B.r X) (s + 4 * δ) :=
  (shearOnly_inputs g).averaged hx ht hu hv

end
end MIPStar.Connes.SixGap
