module

public import Connes.SchurCut.Assemble
public import Connes.JointTest.Allowance

@[expose] public section
/-! A concrete instance of the paired-channel estimate. -/

namespace MIPStar.Connes.FluxFit.Six

open ThomGame.Analysis Ramp
open HalfStack (Stacked)
open HighStart (Launch)
open SlopeCut (Step)
open SchurCut (Targets conditioned Path)
open Climb (imageBound row)
open Crown (tiny)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000

private theorem coverPath : Path (27*tiny 15) (tiny 65) (339*tiny 41) ((9/64)*(tiny 65)^2/(tiny 76)) 7 (1927/65536) (3783*tiny 95) ((695087161218247003/5)*tiny 66) := by
  have h0 : Launch (27*tiny 15) (tiny 65) (339*tiny 41) ((9/64)*(tiny 65)^2/(tiny 76)) (749*tiny 17) (4403*tiny 60) (3429*tiny 24) := by
    constructor <;> norm_num [tiny,CommonCut.w,growth]
  have h1 : Step (27*tiny 15) (tiny 65) (4403*tiny 60) (87*tiny 18) (6601*tiny 72) (3239*tiny 28) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h2 : Step (27*tiny 15) (tiny 65) (6601*tiny 72) (97*tiny 18) (6865*tiny 78) (1089*tiny 38) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h3 : Step (27*tiny 15) (tiny 65) (6865*tiny 78) (97*tiny 17) (4951*tiny 82) (2265*tiny 46) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h4 : Step (27*tiny 15) (tiny 65) (4951*tiny 82) (389*tiny 18) (5923*tiny 86) (6517*tiny 53) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h5 : Step (27*tiny 15) (tiny 65) (5923*tiny 86) (389*tiny 17) (4581*tiny 89) (1949*tiny 56) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h6 : Step (27*tiny 15) (tiny 65) (4581*tiny 89) (1555*tiny 18) (8065*tiny 93) (3017*tiny 61) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have h7 : Step (27*tiny 15) (tiny 65) (8065*tiny 93) (1555*tiny 17) (3783*tiny 95) (5311*tiny 66) := by
    constructor <;> norm_num [tiny,Pulse.activeBudget,imageBound,row]
  have p := ((((((((Path.first h0).step h1 (by norm_num [tiny,growth])).step h2 (by norm_num [tiny,growth])).step h3 (by norm_num [tiny,growth])).step h4 (by norm_num [tiny,growth])).step h5 (by norm_num [tiny,growth])).step h6 (by norm_num [tiny,growth])).step h7 (by norm_num [tiny,growth]))
  convert p using 1 <;> norm_num [tiny]

theorem coverTargets : Targets (27*tiny 15) (tiny 65) (339*tiny 41) ((9/64)*(tiny 65)^2/(tiny 76)) (7025*tiny 25) (3783*tiny 95) (6211*tiny 97) (5*tiny 22) := by
  refine ⟨by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],by norm_num [tiny],_,_,_,(1405/4096),coverPath,by norm_num [tiny,missing],by norm_num [tiny],by norm_num,by norm_num,?_,by norm_num [tiny],by norm_num [tiny]⟩
  constructor <;> norm_num [tiny]

theorem coverSchedule :
    SchurCut.Schedule (27*tiny 15) (tiny 65) (339*tiny 41) (tiny 76) ((9/64)*(tiny 65)^2/(tiny 76)) := by
  constructor
  · constructor <;> norm_num [tiny,Wide.lam,CommonCut.w]
  norm_num [tiny,Wide.lam]

theorem cover {d h : ℕ} [NeZero d] [NeZero h] (U : Fin h → UnitaryMatrix d)
    {x : ℝ} (g : Thermal.Paired U x) (hb : x ≤ tiny 65) :
    ∃ n m, Nonempty (Stacked U (7025*tiny 25) ((3783*tiny 95)) (5*tiny 22/256) (FullCap.price d m ((6211*tiny 97))) n m) :=
  conditioned U g hb (fun f => JointTest.quality f (by norm_num [tiny]) (by norm_num [tiny] : (1/2:ℝ)^90 ≤ (tiny 76))) coverSchedule coverTargets

end MIPStar.Connes.FluxFit.Six
