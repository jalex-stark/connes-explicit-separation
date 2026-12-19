import Connes.Phase3Wing.Silica

/-! State binary gaps in the same units as the perfect games,
retaining the non-unit commuting value. The sharper fractional
coefficient remains in the original result. -/
namespace MIPStar.Connes.Phase3Gap.FlintBinary
open Crown Phase3Wing.Silica
variable {k m x y b r : ℕ} {g : CGame}

structure Result (g : CGame) (x y b : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = y
  nA : g.nA = 2
  nB : g.nB = 2
  weights : g.weights.length = x*y
  co : g.coValue = 3059/3222
  finite : g.qValue ≤ g.coValue - tiny b
  strict : g.qValue < g.coValue

theorem roundDown (s : Phase3Wing.Silica.Result g x y b) :
    Result g x y (b+7) := by
  refine ⟨s.valid,s.nX,s.nY,s.nA,s.nB,s.weights,s.co,s.finite.trans ?_,s.strict⟩
  rw [s.co]
  apply sub_le_sub_left
  have t : 0 ≤ tiny b := (tiny_pos _).le
  unfold tiny at t ⊢
  rw [pow_add]
  linarith only [t]

theorem split (p : k+m=97) (h : ¬ Point.Witness (tiny r)) :
    Result (slice p) (60+k) (60+m) (2*r+99) :=
  roundDown (slice_of p h)

theorem balanced (h : ¬ Point.Witness (tiny r)) :
    Result Phase3Wing.Silica.balanced 108 109 (2*r+99) :=
  roundDown (balanced_of h)

theorem narrow (h : ¬ Point.Witness (tiny r)) :
    Result Phase3Wing.Silica.thin 60 157 (2*r+99) :=
  roundDown (thin_of h)

#print axioms roundDown
#print axioms split
#print axioms balanced
#print axioms narrow
end MIPStar.Connes.Phase3Gap.FlintBinary
