import Deprecated.Connes.Phase3Small.GrainLinks
import Deprecated.Connes.Phase3Small.LarkClosed
import Deprecated.Connes.Phase3Small.QuillClosed

namespace MIPStar.Connes.Phase3Small
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem Quill.profile : Grain.Fits Quill.centers := by decide +kernel
theorem Lark.profile : Grain.Fits Lark.centers := by decide +kernel

#print axioms Quill.profile
#print axioms Lark.profile
end MIPStar.Connes.Phase3Small
