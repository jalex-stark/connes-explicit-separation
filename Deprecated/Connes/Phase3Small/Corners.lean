import Connes.Phase3Small.Corners
import Deprecated.Connes.Phase3Small.Snap

/-! Declarations formerly in `Connes.Phase3Small.Corners` that no main theorem uses. -/

/-! Fourier expansion of a corner under either noninitial row. The
identity, the parallel column and the two crossed columns cost
1, 3, 8 and 8, respectively, before division by four. -/
namespace MIPStar.Connes.Phase3Small.Snap
open Square Matrix AltPort
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (g : Snap T ε)

theorem F_inv (i : I) : (g.F i)⁻¹ = g.F i := (g.p 1).shift_inv i

theorem to_zero (i : I) : Step (5*ε) (g.atC i) (g.atC 0) (g.F i) (g.B i) := by
  simpa only [plus_self] using g.shift_step i i

theorem size_le (i : I) : size (g.atC i) ≤ size (g.atC 0) + 5*ε := by
  have h := Square.Close.bound (g.to_zero i)
  rwa [size,size,L,R,rectHSNorm_unitary_mul,rectHSNorm_mul_unitary] at h

end
end MIPStar.Connes.Phase3Small.Snap
