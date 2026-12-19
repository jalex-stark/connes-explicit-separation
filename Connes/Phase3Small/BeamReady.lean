import Connes.Phase3Small.BeamProfile
import Connes.Phase3Small.LarkClosed
import Connes.Phase3Small.QuillClosed

namespace MIPStar.Connes.Phase3Small
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem Quill.beamProfile : Beam.Fits Quill.centers := by decide +kernel
theorem Lark.beamProfile : Beam.Fits Lark.centers := by decide +kernel

#print axioms Quill.beamProfile
#print axioms Lark.beamProfile
end MIPStar.Connes.Phase3Small
