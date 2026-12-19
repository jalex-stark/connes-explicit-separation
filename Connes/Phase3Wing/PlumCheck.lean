import Connes.Phase3Wing.PlumData
import Connes.Phase3Wing.CleanGuide
import Connes.ClipChunks

/-! Each positive comparison is certified by a measured gate or box.
The support check singles out exactly where the signed readout is needed. -/
namespace MIPStar.Connes.Phase3Wing.Plum

open Square Prism
open Harp (table plan)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem paired : Pack.paired scheme = true := by decide

theorem good : valid scheme find = true := by decide

theorem all_done : complete find 2 = true := by decide

theorem permits : Clip.permits (Fin.append scheme extra) guide = true := by decide

private theorem first :
    ((Wire.rules table plan).take 208).all
      (Clip.entails (Fin.append scheme extra) guide) = true := by decide

private theorem last :
    ((Wire.rules table plan).drop 208).all
      (Clip.entails (Fin.append scheme extra) guide) = true := by decide

theorem enough :
    Clip.enough (Fin.append scheme extra) guide table plan = true :=
  Clip.together 208 first last

private theorem front :
    ((Clip.rules scheme).take 131).all
      (Clip.certifies table plan witness) = true := by decide

private theorem back :
    ((Clip.rules scheme).drop 131).all
      (Clip.certifies table plan witness) = true := by decide

theorem honest : Clip.honest table plan scheme witness = true :=
  Clip.together 131 front back

theorem count : (Clip.rules scheme).length = 261 := by decide

theorem safe : ((Clip.rules scheme).all (fun r =>
    (witness r.x).hit r.y != (18,1) || (witness r.x).left == .inl 18)) = true := by decide

theorem direct : Refine.Direct table plan (Fin.append scheme extra) guide :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem early : directPairs 98 guide = true := by decide +kernel

#print axioms paired
#print axioms count
#print axioms good
#print axioms honest
#print axioms enough
#print axioms safe
#print axioms direct
#print axioms early
end MIPStar.Connes.Phase3Wing.Plum
