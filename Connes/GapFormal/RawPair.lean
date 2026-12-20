import Connes.GapFormal.RawSlots

/-! costlines.tex. Exact second moment for an arbitrary vector-valued observation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

/-- Mean of a point vector along a parameterized raw line (sec:planes). -/
def along (f : Point F → ι → ℂ) (w : L) := (Par).mean fun i => f (s.atPt w i)

omit [Fintype ι] in
/-- The overall line mean is the uniform point mean (sec:planes). -/
lemma along_mean (f : Point F → ι → ℂ) : (Lns).mean (s.along f) = (Pts).mean f := by
  funext i
  apply Complex.ext
  · simp only [along,(mean_coords ..).1]
    exact s.mass (fun x => (f x i).re)
  · simp only [along,(mean_coords ..).2]
    exact s.mass (fun x => (f x i).im)

/-- Separate equal and distinct parameters in the centered inner product (sec:planes). -/
lemma inner (f : Point F → ι → ℂ) (i j : T) :
    (Lns).E (fun w => ip (f (s.atPt w i)) (f (s.atPt w j))) =
    N₂ ((Pts).mean f) + if i = j then var (Pts) f else 0 := by
  by_cases a : i = j
  · rw [if_pos a,a]
    simp only [ip_self,s.single j (fun x => N₂ (f x)),var]
    ring
  rw [if_neg a,add_zero,s.pair i j a (fun x y => ip (f x) (f y))]
  simp only [← Draw.mean_ip,← Draw.ip_mean,ip_self]

/-- Compute the second moment of a raw line mean exactly (sec:planes). -/
lemma along_second (f : Point F → ι → ℂ) :
    (Lns).E (fun w => N₂ (s.along f w)) =
    N₂ ((Pts).mean f) + 1/262144 * var (Pts) f := by
  have h (w) : N₂ (s.along f w) =
      (Par).E (fun i => (Par).E fun j => ip (f (s.atPt w i)) (f (s.atPt w j))) := by
    rw [← ip_self,along,Draw.ip_mean]
    simp only [Draw.mean_ip]
  simp_rw [h]
  rw [Draw.flip]
  refine Eq.trans (Draw.cong _ (g := fun _ => N₂ ((Pts).mean f) +
    1/262144 * var (Pts) f) ?_) (Draw.const ..)
  intro i
  rw [Draw.flip]
  simp only [s.inner,Draw.add,Draw.const,s.diagonal]

/-- Bound variance of line means by the chosen reciprocal rate (sec:planes). -/
theorem along_bound (f : Point F → ι → ℂ) :
    var (Lns) (s.along f) ≤ rep * var (Pts) f := by
  rw [var,s.along_second,s.along_mean,rep]
  linarith only [var_nn (Pts) f]

#print axioms along_second
#print axioms along_bound
end Slots
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
