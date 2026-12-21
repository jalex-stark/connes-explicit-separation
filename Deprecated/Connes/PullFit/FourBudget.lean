import Deprecated.Connes.Inset.Estimate
import Connes.CapPrice.Weighted
import Connes.Snap.Model
import Deprecated.Connes.ShortBand.Global
import Deprecated.Connes.CapPrice.Pooled

/-! A concrete budget for the full return comparison. -/

namespace MIPStar.Connes.PullFit.Four
open Terminal Crown
open Inset (moment)
noncomputable section

def tuned : Profile := ⟨256,(3069*tiny 40),(1405*tiny 47),(4417*tiny 23),(1535*tiny 35),(2127*tiny 16),(4257*tiny 17),(1583*tiny 33)⟩

def window : Window := ⟨24,120,(641*tiny 51),(6099*tiny 62),0,0,0,(5985*tiny 42)⟩

def scheme : Plan := ⟨tuned,window,(23*tiny 20),(3017*tiny 113),(2935*tiny 112),(641*tiny 59),(tiny 79),(1243*tiny 60),((1/23)*tiny 59)⟩

set_option exponentiation.threshold 2048
set_option maxHeartbeats 1000000

def radius : ℝ := (399*tiny 12)

def allowance : ℝ := (1535*tiny 39)

end
end MIPStar.Connes.PullFit.Four
