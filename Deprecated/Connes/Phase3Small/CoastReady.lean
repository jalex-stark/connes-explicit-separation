import Deprecated.Connes.Phase3Small.CoastCost
import Deprecated.Connes.Phase3Small.GrainReady

namespace MIPStar.Connes.Phase3Small
set_option maxHeartbeats 3500000
set_option maxRecDepth 32768

theorem Quill.paid : Coast.Paid (w:=Quill.mask) Quill.centers Quill.sheet QuillPayload.board 600000 :=
  Coast.certify (w:=Quill.mask) _ _ _ (by decide +kernel)

theorem Lark.paid : Coast.Paid (w:=Lark.mask) Lark.centers Lark.sheet LarkPayload.board 600000 :=
  Coast.certify (w:=Lark.mask) _ _ _ (by decide +kernel)

#print axioms Quill.paid
#print axioms Lark.paid
end MIPStar.Connes.Phase3Small
