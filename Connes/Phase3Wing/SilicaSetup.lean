import Connes.Phase3Wing.Nacre
import Connes.PinBalance.Final
import Connes.PinScore.Validate
import Connes.Phase3Wing.SilicaTwin

/-! Direct checks for the binary compiler on the 97-row scheme.
The unpaired source has exactly 260 tested pairs. -/
namespace MIPStar.Connes.Phase3Wing.Silica
open Nacre PinScore PinSide
set_option maxRecDepth 65536
set_option maxHeartbeats 4200000

theorem ready : PinScore.Ready scheme := validate scheme
  (by decide) (by decide) (by decide) (by decide)

theorem active : PinScore.Active scheme := ⟨by decide,by decide⟩

theorem tags : (draws scheme).length = 163 := by decide
theorem cells : (touched scheme).length = 125 := by decide

theorem source_mass : (Clip.spec scheme).pairs.length = 260 :=
  (Clip.spec scheme).mass.symm.trans Nacre.exact_size.1

def freeColumn (i : Fin 97) : Fin 60 := if claimed scheme i 59 then 0 else 59

theorem free : Free scheme freeColumn := by
  unfold Free
  decide

theorem mass : sizeWeight scheme = 6444 := by
  rw [sizeWeight,tags,cells]

theorem level : base scheme = 3059/3222 := by
  rw [base,mass,tags]
  norm_num

theorem factor (δ : ℝ) : PinSide.gap scheme δ = 13 * δ / 895 := by
  rw [PinSide.gap,mass,source_mass]
  norm_num
  ring

variable {k m : ℕ}
def slice (h : k+m=97) : CGame :=
  PinBalance.compile scheme freeColumn (finSumFinEquiv.trans (finCongr h))

def balanced : CGame := slice (k:=48) (m:=49) rfl
def thin : CGame := PinSide.compile scheme freeColumn

#print axioms ready
#print axioms active
#print axioms free
#print axioms level
#print axioms factor
end MIPStar.Connes.Phase3Wing.Silica
