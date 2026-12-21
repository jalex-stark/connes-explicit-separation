import Deprecated.Connes.Phase3Small.TidePins
import Deprecated.Connes.Phase3Small.CoastReady

namespace MIPStar.Connes.Phase3Small
set_option maxHeartbeats 3500000
set_option maxRecDepth 32768

theorem Quill.ready2 : Tide.Ready (w:=Quill.mask) Quill.centers Quill.sheet
    QuillPayload.plan Braid.Frame.table := by decide +kernel

theorem Lark.ready2 : Tide.Ready (w:=Lark.mask) Lark.centers Lark.sheet
    LarkPayload.plan Braid.Frame.table := by decide +kernel

#print axioms Quill.ready2
#print axioms Lark.ready2
end MIPStar.Connes.Phase3Small
