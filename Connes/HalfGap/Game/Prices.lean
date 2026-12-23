import Connes.HalfGap.Base
import Connes.HalfGap.Game.PrefixBudget
import Connes.HalfGap.Game.Reinsert

/-! Five spectral nodes per row plus the two common prices.
The coefficients were found numerically; every inequality is checked by the kernel. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Prices
open Signal Image Moving Wire.Protocol HS.Fine Finset Real
open Connes.Dinur Connes.Dinur.HalfGapRun
set_option maxHeartbeats 6000000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096

lemma shield0 :
    Charge (1037810469/500000000) (4463460581/1000000000)
      (463890583/125000000) := by
  apply Charge.check (40969206431/50000000000) 12
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma move0 :
    Charge (1062023290233/1000000000000) (3289414969/1000000000)
      (2387848467/1000000000) := by
  apply Charge.check (294178848561/500000000000) 11
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma sum0 :
    Charge (288161847712513/1000000000000) (418573705598251/500000000000)
      (310395654267/500000000) := by
  apply Charge.check (155991457043/250000000000) 14
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma prefixRate0 : ScalePrice.Support
    (54415599/100000000) (11914162241/5000000000) := by
  refine ⟨by norm_num,?_⟩
  apply Charge.check (54415599/100000000) 12
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma crossRate0 : ScalePrice.Support
    ((82721450872221/125000000000000)/2) (2*(35497143381/20000000000)) := by
  refine ⟨by norm_num,?_⟩
  apply Charge.check (82721450872221/250000000000000) 11
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma shield1 :
    Charge (1008609111/1000000000) (54466933/25000000)
      (226004607/125000000) := by
  apply Charge.check (816100773013/1000000000000) 12
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma move1 :
    Charge (1005958014631/1000000000000) (836994777/1000000000)
      (1191733059/1000000000) := by
  apply Charge.check (1858627381079/1000000000000) 15
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma sum1 :
    Charge (131489692036687/500000000000) (55485024856197/250000000000)
      (156410053867/500000000) := by
  apply Charge.check (1836795895607/1000000000000) 18
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma prefixRate1 : ScalePrice.Support
    (11510289/6250000) (237686697/200000000) := by
  refine ⟨by norm_num,?_⟩
  apply Charge.check (11510289/6250000) 16
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

lemma crossRate1 : ScalePrice.Support
    ((1693897097148837/625000000000000)/2) (2*(421111891/625000000)) := by
  refine ⟨by norm_num,?_⟩
  apply Charge.check (1693897097148837/1250000000000000) 15
  all_goals norm_num [Charge.partialExp,sum_range_succ,Nat.factorial]

def book : Fin 12 → Penalty :=
  ![separation_charge.node,
    Penalty.projected,
    shield0.node,
    move0.node,
    sum0.node,
    prefixRate0.funds.node,
    crossRate0.funds.node,
    shield1.node,
    move1.node,
    sum1.node,
    prefixRate1.funds.node,
    crossRate1.funds.node]

lemma basic : Basics book :=
  ⟨separation_charge.funds ⟨0,rfl⟩,⟨1,rfl⟩⟩

end MIPStar.GapFormal.HalfGap.Prices
end
