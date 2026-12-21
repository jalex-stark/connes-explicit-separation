import Deprecated.Connes.Phase3Wing.TwillMixBase
import Deprecated.Connes.Phase3Gap.Bridge
import Deprecated.Connes.Phase3Small.Capture

/-! Declarations formerly in `Connes.Phase3Wing.TwillMix` that no main theorem uses. -/

/-! A finite certificate for mixtures of direct and length-three paths.
A central row with cheap comparisons controls the selector price. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Mux Finset Phase3Small Phase3Gap
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {T : Rect d k} {δ θ : ℝ}
    {m : Mask X Y} {g : Grid X Y}
    {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}
    {f : J → J → ℕ} {a b c : ℕ}

instance [∀ i j, Decidable (m i j)] : Decidable (Schedule g m f a b c) := by
  unfold Schedule
  infer_instance

namespace Schedule
variable (z : Schedule g m f a b c) (t : Links m g P Q T θ)
  (v : g.Covers (g.indirect m))

end Schedule
end
end MIPStar.Connes.Phase3Wing.Twill
