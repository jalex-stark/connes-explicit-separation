import Connes.Phase3Wing.GlazeCheck
import Connes.Phase3Small.Gull
import Connes.Phase3Small.Wren
import Connes.Phase3Small.Tern
import Connes.Phase3Small.Finch

namespace MIPStar.Connes.Phase3Wing.Glaze
open Phase3Small
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
theorem quill : Checked (standard (w:=Quill.mask) Quill.centers) Quill.sheet
    QuillPayload.plan Braid.Frame.table := by decide +kernel
#print axioms quill
theorem gull : Checked (standard (w:=Gull.mask) Gull.centers) Gull.sheet
    GullPayload.plan Braid.Frame.table := by decide +kernel
#print axioms gull
theorem wren : Checked (standard (w:=Wren.mask) Wren.centers) Wren.sheet
    WrenPayload.plan Braid.Frame.table := by decide +kernel
#print axioms wren
theorem tern : Checked (tilted (w:=Tern.mask) Tern.centers) Tern.sheet
    TernPayload.plan Braid.Frame.table := by decide +kernel
#print axioms tern
theorem lark : Checked (standard (w:=Lark.mask) Lark.centers) Lark.sheet
    LarkPayload.plan Braid.Frame.table := by decide +kernel
#print axioms lark
theorem finch : Checked (standard (w:=Finch.mask) Finch.centers) Finch.sheet
    FinchPayload.plan Braid.Frame.table := by decide +kernel
#print axioms finch
end MIPStar.Connes.Phase3Wing.Glaze
