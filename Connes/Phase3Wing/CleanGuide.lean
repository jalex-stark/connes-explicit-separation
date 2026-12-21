import Connes.Phase3Wing.CleanAngle
import Connes.Phase3Wing.CleanKey

/-! Transfer the primary comparisons through the guide without widening
them to the tolerance of the secondary comparisons. -/
namespace MIPStar.Connes.Phase3Wing.Refine
open Matrix AltPort Square Trit Clip Cross
open scoped MatrixOrder ComplexOrder
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 65536
variable {d k w l n m u : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {g : Registers T Q δ} {s : Scheme l w}
  {s' : Scheme u w} {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w}

structure Keys (t : Wire.Play c p T η) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  row : ∀ x i, Square.Close δ (active (t.X x i)*T) (T*t.W x (Trit.key c x) i)
  box : ∀ y i, Square.Close δ (active (t.Y y i)*T)
    (T*t.W (c.X 0) (c.color y) (Wire.phase (c.color y) i))

structure Direct (c : Board n m) (p : Wire.Plan n w) (s : Scheme l w)
    (z : Guide l w n m) : Prop where
  row : ∀ x i, (target s (z (mainQ x i))).key = (p.addr x (Trit.key c x),i)
  box : ∀ y i, (target s (z (checkQ y i))).key =
    (p.addr (c.X 0) (c.color y),Wire.phase (c.color y) i)

end
end MIPStar.Connes.Phase3Wing.Refine
