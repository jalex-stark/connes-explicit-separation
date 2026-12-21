import Connes.LowerBd.FiveData

namespace MIPStar.LowerBd.Five.Kernel
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem half0_ok : eqKV half0 target0 = true := by decide +kernel
end MIPStar.LowerBd.Five.Kernel
