import Connes.GapFormal.FeedMask

/-! costfirst.tex. A shift along the given direction on line mode. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] (d : Control F) (i : Side)
variable (m : Mode) (t : Bool) (u : V F)

/-- Combine public and filler fields with the shift along the chosen direction
(sec:intermediate). -/
def expose : (Geo F × Fill F) →ₗ[F] Geo F × Pad F where
  toFun x := (mask m t x.1 + (x.2.2.1 - mask m t x.2.2.1) - x.2.1 • onLine m u,x.2.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add,add_smul]
    congr 1
    abel
  map_smul' a x := by
    simp [smul_add,smul_sub,mul_smul]

/-- Choose a preimage of the required geometry and padding (sec:intermediate). -/
def locate : (Geo F × Pad F) →ₗ[F] Geo F × Fill F where
  toFun x := (mask m t x.1,0,x.1 - mask m t x.1,x.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add,add_zero]
    simp only [add_sub_add_comm]
  map_smul' a x := by
    simp [smul_sub]

/-- Package geometry exposure and its section as an adaptive access (sec:intermediate). -/
def geometry : Access F (Geo F × Fill F) (Geo F × Pad F) where
  get := expose m t u
  put := locate m t
  back x := by
    simp only [expose,locate,LinearMap.coe_mk,AddHom.coe_mk,map_sub,twice,zero_smul,
      sub_self,sub_zero,add_sub_cancel]

#print axioms geometry
end MIPStar.GapFormal.ScalePrice.Feed
