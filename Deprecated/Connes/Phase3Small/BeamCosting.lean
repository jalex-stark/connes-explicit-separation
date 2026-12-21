import Connes.Phase3Small.BeamCosting
import Deprecated.Connes.Phase3Small.DriftRead
import Deprecated.Connes.Phase3Weft.Strong

/-! Declarations formerly in `Connes.Phase3Small.BeamCosting` that no main theorem uses. -/

/-! Each unchanged question has a bound chosen by its number of labels.
For a moved question, charge each representative test together with the
two pin costs of that same moved row. All costs are in tenths. -/
namespace MIPStar.Connes.Phase3Small.Beam
open Square Matrix Finset Weft
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers) (s : Relay l (m+t))
    (u : Layout n l t) (c : Board n m)

instance (i : Fin t) (f : Face l) : Decidable (Reliable (w:=w) r s u c i f) := by
  unfold Reliable; infer_instance

instance : Decidable (Checked (w:=w) r s u c) := by unfold Checked; infer_instance

set_option maxHeartbeats 5500000
set_option maxRecDepth 32768

theorem quill : Checked (w:=Quill.mask) Quill.centers Quill.sheet
    QuillPayload.plan Braid.Frame.table := by decide +kernel
theorem lark : Checked (w:=Lark.mask) Lark.centers Lark.sheet
    LarkPayload.plan Braid.Frame.table := by decide +kernel
#print axioms quill
#print axioms lark
end MIPStar.Connes.Phase3Small.Beam
