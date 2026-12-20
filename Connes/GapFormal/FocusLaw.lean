import Connes.GapFormal.AddressDrift
import Connes.GapFormal.AddressGap

/-! Dinur/paper/costreuse.tex, the exact signed correction and the
variance in the law of three events. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

variable {X T I : Type} [Fintype X] [Fintype T] [Fintype I]


/-- Conditional law of the two vectors used to compute a midpoint. At the full comparison the two
laws will be point masses (sec:reuse). -/
structure Origins (T X : Type) [Fintype X] where
  left : T → Draw X
  right : T → Draw X

namespace Origins
variable (a : Origins T X) (p : Draw T) (u v : X → I → ℂ)

/-- Midpoint of the two conditional vector means (sec:reuse). -/
def center (i : T) := (a.left i).center (a.right i) u v
/-- Spread about the conditional midpoint (sec:reuse). -/
def variance (i : T) := (a.left i).variation (a.right i) u v (a.center u v i)
/-- Average of two marginal scores over the common origin (sec:reuse). -/
def score (f g : X → ℝ) :=
  p.E fun z => ((a.left z).E f+(a.right z).E g)/2

variable {c : ℝ} (E : T → Op I) (C : T → I → ℂ)
  (hc : ∀ z, Orth (E z)) (hm : ∀ z, N₂ (a.center u v z-C z) ≤ c*a.variance u v z)

/-- Assemble a local event with its center and displacement guarantee (sec:reuse). -/
def focus (hc : ∀ z, Orth (E z))
    (hm : ∀ z, N₂ (a.center u v z-C z) ≤ c*a.variance u v z) : Focus T I c where
  E := E
  m := a.center u v
  C := C
  w := a.variance u v
  proj := hc
  pos _ := Draw.variation_nn ..
  move := hm

/-- Recover the displacement allowance from the conditional squared distances (sec:reuse). -/
theorem deviation (ξ : I → ℂ) :
    (a.focus u v E C hc hm).variation p ξ =
    a.score p (fun x => N₂ (u x-ξ)) (fun y => N₂ (v y-ξ)) := by
  refine p.cong fun z => ?_
  change N₂ (ξ-a.center u v z)+a.variance u v z =
    (a.left z).variation (a.right z) u v ξ
  rw [change_center u v (a.left z) (a.right z) ξ,Stack.flip_sub,add_comm]
  rfl

/-- Express the signed correction as an average of linear displacement terms (sec:reuse). -/
theorem offset (ξ : I → ℂ) :
    (a.focus u v E C hc hm).correction p ξ =
    a.score p (fun x => ip ξ (ξ-u x)) (fun y => ip ξ (ξ-v y)) := by
  refine p.cong fun z => ?_
  change ip ξ (ξ-a.center u v z) = _
  simp only [center,Draw.center,ip_sub_r,ip_smul_r,ip_add_r,Draw.mean_ip,
    Draw.sub,Draw.const]
  ring

end Origins
#print axioms Origins.deviation
#print axioms Origins.offset
end MIPStar.GapFormal.ScalePrice
