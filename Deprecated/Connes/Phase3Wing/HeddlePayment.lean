import Connes.Phase3Wing.HeddlePayment
import Deprecated.Connes.Phase3Gap.PointPayload
import Deprecated.Connes.Phase3Gap.Bridge

/-! Declarations formerly in `Connes.Phase3Wing.HeddlePayment` that no main theorem uses. -/

/-! Copied slots are allowed on the first square row. Its complete
acceptance predicate compares a single sign, including for side tests. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap
open Tradeoff.Single
open Double (bitA)
open Win (sign gray side ends colsign)
open Twill (Echo)
noncomputable section
variable {a b n m l t d k : ℕ} {p : Plan a b l (m+t)} {s : Weft.Layout n l t}
  {c : Board n m} {T : Rect d k} {δ θ : ℝ} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid (s.board c)}

instance : Decidable (Single p s c) := by unfold Single; infer_instance

end
end MIPStar.Connes.Phase3Wing.Heddle
