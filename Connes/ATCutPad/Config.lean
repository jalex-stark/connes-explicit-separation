module

public import Connes.ATCutPad.Scale
public import Connes.Spare.Recovered

@[expose] public section
/-!
# Physical transfer budget

Only the physical transfer uses the trace denominator and the
rounding allowance. The subsequent marked-word tests depend solely
on the factor, distance and energy in Terminal.Regular.
-/
namespace MIPStar.Connes.ATCutPad

open Matrix ThomGame.Analysis Crown Terminal
open Spare (Recovered)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h m : ℕ} {p q : Profile}

structure Admissible (p : Profile) : Prop where
  factor : 0 < p.factor
  error : 0 ≤ p.error
  omitCost : 0 ≤ p.omitCost
  spare : p.rounding ≤ (1/2)^28
  compression : 2*((1/2)^28 + p.lost + p.rounding) ≤ p.omitCost^2
  near : p.omitCost + p.factor * (2*p.move) + p.error ≤ p.distance
  inclusion : 2*(p.error + 2*p.move) ≤ p.energy

/-- Change only auxiliary fields that do not occur in either regularity test. -/
theorem relabel {U : Fin h → UnitaryMatrix d} {A : StarSubalgebra ℂ (CMatrix d)}
    (hp : Regular p U A) (hf : p.factor = q.factor)
    (hd : p.distance = q.distance) (he : p.energy = q.energy) : Regular q U A := by
  constructor
  · intro X hx
    rw [←hf,←hd]
    exact hp.distance X hx
  · intro X hx hn
    rw [←he]
    exact hp.energy X hx hn

/-- As in Spare.Recovered, rescale only the denominator of the two estimates. -/
def scaled [NeZero d] {W : Fin h → UnitaryMatrix m} (hp : Admissible p)
    (H : Recovered p d W) : Recovered p (size d) W where
  N := H.N
  pos := H.pos
  L := H.L
  iso := H.iso
  D := H.D
  distance := by
    intro X hx
    obtain ⟨Z,hz,hzn,hq⟩ := H.distance X hx
    refine ⟨Z,hz,hzn,?_⟩
    rw [Move.scale_norm (d := d) (size d), Move.scale_energy (d := d) (size d),
      Real.sqrt_mul (by positivity)]
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_left_comm _ p.factor]
    exact add_le_add le_rfl (mul_le_of_le_one_left hp.error (scale_le d))
  energy := by
    intro X hx hn
    exact (Real.sqrt_le_sqrt (shrink_energy W W _)).trans (H.energy X hx hn)

end
end MIPStar.Connes.ATCutPad
