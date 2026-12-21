import Connes.LowerBd.FiveData

namespace MIPStar.LowerBd.Five.Kernel
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
theorem final_cap_eq : finalCap = -35546 := by decide +kernel
theorem rels_odd : drels.all (fun t => oddSWord t.1) = true := by decide +kernel
theorem rels_weight : relWeight drels = 639375844 := by decide +kernel
theorem cols_len : dcols.all (fun c => c.w.length ≤ 4) = true := by decide +kernel
theorem target0_len : target0.length ≤ 2048 := by decide +kernel
theorem target1_len : target1.length ≤ 2048 := by decide +kernel
theorem dcols_len : dcols.length ≤ 128 := by decide +kernel
theorem relGroups_len : relGroups.length ≤ 512 := by decide +kernel
theorem relGroups_sublen : relGroups.all (fun g => g.1.length ≤ 64) = true := by decide +kernel
end MIPStar.LowerBd.Five.Kernel
