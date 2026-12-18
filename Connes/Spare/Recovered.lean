module

public import Connes.Spare.Channel

@[expose] public section
/-! A recovered model at arbitrary trace denominator d.
The intertwining energy remains on the physical space of W. -/
namespace MIPStar.Connes.Spare

open Matrix ThomGame.Analysis Crown Terminal
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {d h m : ℕ} {p : Profile} {r : Plan}

structure Recovered (p : Profile) (d : ℕ) (W : Fin h → UnitaryMatrix m) where
  N : ℕ
  pos : NeZero N
  L : Matrix (Fin N) (Fin m) ℂ
  iso : Lᴴ * L = 1
  D : StarSubalgebra ℂ (CMatrix N)
  distance : ∀ X, matrixOpNorm X ≤ 1 → ∃ Z ∈ D, matrixOpNorm Z ≤ 1 ∧
    rectHSNorm d (L * X * Lᴴ - Z) ≤
      p.factor * Real.sqrt (matrixIntertwiningEnergy d W W X) + p.error
  energy : ∀ Z ∈ D, matrixOpNorm Z ≤ 1 →
    Real.sqrt (matrixIntertwiningEnergy d W W (Lᴴ * Z * L)) ≤ p.error

theorem Recovered.small {W : Fin h → UnitaryMatrix m} (H : Recovered p d W) :
    Move.Small H.L := Move.small_pi (by rw [H.iso]; exact .one _)

def Recovered.scaled [NeZero d] {W : Fin h → UnitaryMatrix m} (hp : Direct.Admissible p)
    (H : Recovered p d W) : Recovered p (Relax.size d) W where
  N := H.N
  pos := H.pos
  L := H.L
  iso := H.iso
  D := H.D
  distance := by
    intro X hx
    obtain ⟨Z,hz,hzn,hq⟩ := H.distance X hx
    refine ⟨Z,hz,hzn,?_⟩
    rw [Move.scale_norm (d := d) (Relax.size d), Move.scale_energy (d := d) (Relax.size d),
      Real.sqrt_mul (by positivity)]
    apply (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)).trans
    rw [mul_add,mul_left_comm _ p.factor]
    exact add_le_add le_rfl (mul_le_of_le_one_left hp.error (Relax.scale_le d))
  energy := by
    intro X hx hn
    exact (Real.sqrt_le_sqrt (Relax.shrink_energy W W _)).trans (H.energy X hx hn)

end
end MIPStar.Connes.Spare
