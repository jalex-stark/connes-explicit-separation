import Connes.Phase3Wing.Loom

/-! State binary gaps in the same units as the perfect games,
retaining the non-unit commuting value. The sharper fractional
coefficient remains in the original result. -/
namespace MIPStar.Connes.Phase3Gap.Binary
open Crown Phase3Wing.Loom
variable {k m x y b r : ℕ} {g : CGame}

structure Result (g : CGame) (x y b : ℕ) : Prop where
  valid : g.IsValid
  nX : g.nX = x
  nY : g.nY = y
  nA : g.nA = 2
  nB : g.nB = 2
  weights : g.weights.length = x*y
  co : g.coValue = 3097/3262
  finite : g.qValue ≤ g.coValue - tiny b
  strict : g.qValue < g.coValue

theorem roundDown (s : Phase3Wing.Loom.Result g x y b) :
    Result g x y (b+7) := by
  refine ⟨s.valid,s.nX,s.nY,s.nA,s.nB,s.weights,s.co,s.finite.trans ?_,s.strict⟩
  rw [s.co]
  apply sub_le_sub_left
  have t : 0 ≤ tiny b := (tiny_pos _).le
  unfold tiny at t ⊢
  rw [pow_add]
  linarith only [t]

theorem split (p : k+m=98) (h : ¬ Point.Witness (tiny r)) :
    Result (slice p) (61+k) (61+m) (2*r+99) :=
  roundDown (slice_of p h)

theorem balanced (h : ¬ Point.Witness (tiny r)) :
    Result Phase3Wing.Loom.balanced 110 110 (2*r+99) :=
  roundDown (balanced_of h)

theorem narrow (h : ¬ Point.Witness (tiny r)) :
    Result Phase3Wing.Loom.thin 61 159 (2*r+99) :=
  roundDown (thin_of h)

#print axioms roundDown
#print axioms split
#print axioms balanced
#print axioms narrow
end MIPStar.Connes.Phase3Gap.Binary
