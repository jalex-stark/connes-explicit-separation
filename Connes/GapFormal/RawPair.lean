import Connes.GapFormal.RawAverage

/-! costlines.tex. Full random parameterized lines, with a padded point and scalar alphabet (sec:planes). -/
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

section
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

/-- The incidence law. The prompt can depend on the slot. This allows a line measurement followed
by a single coarse graining at its requested parameter. -/
structure Slots (e : Geometry F) (L T : Type) [Fintype L] [Fintype T]
    [Nonempty L] [Nonempty T] where
  atPt : L → T → Point F
  prompt : L → T → Line F
  size : Fintype.card T = 262144
  incidence : ∀ g : Point F → Line F → ℝ,
    (Pts).E (fun x => (e.lines x).E (g x)) =
      (Draw.uniform L).E (fun w => (Draw.uniform T).E
        fun i => g (atPt w i) (prompt w i))
  single : ∀ i (g : Point F → ℝ),
    (Draw.uniform L).E (fun w => g (atPt w i)) = (Pts).E g
  pair : ∀ i j, i ≠ j → ∀ g : Point F → Point F → ℝ,
    (Draw.uniform L).E (fun w => g (atPt w i) (atPt w j)) = (Pts).E (fun x => (Pts).E (g x))

variable [DecidableEq F] (s : Slots e L T)

/-- An instrument is obtained by reading a single projective line measurement. -/
structure Probe (s : Slots e L T) (M : Instruments F ι) (B : Type) [Fintype B] where
  Q : L → Projectors B ι
  read : L → T → B → F
  observed : ∀ w i, (scan e M).P (s.atPt w i) (s.prompt w i) =
    HS.coarse (Q w) (read w i)
  collision : ∀ w, HS.Collision (Par) (read w) err

namespace Slots

include s in
omit [DecidableEq F] in
/-- A single parameter has uniform mass one over 262144. -/
lemma diagonal [DecidableEq T] (i : T) (x : ℝ) :
    (Par).E (fun j => if i = j then x else 0) = 1/262144*x := by
  simp only [Draw.uniform,Draw.E,← Finset.mul_sum,sum_ite_eq,mem_univ,if_true]
  rw [s.size]
  norm_num

omit [DecidableEq F] in
/-- Sampling a raw line and parameter gives the uniform point law. -/
lemma mass (g : Point F → ℝ) :
    (Lns).E (fun w => (Par).E fun i => g (s.atPt w i)) = (Pts).E g := by
  rw [Draw.flip]
  simp only [s.single,Draw.const]

end Slots

end

/-! Exact second moment for an arbitrary vector-valued observation (sec:planes). -/

omit [DecidableEq ι]
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Slots
variable (s : Slots e L T)

/-- Mean of a point vector along a parameterized raw line. -/
def along (f : Point F → ι → ℂ) (w : L) := (Par).mean fun i => f (s.atPt w i)

omit [Fintype ι] in
/-- The overall line mean is the uniform point mean. -/
lemma along_mean (f : Point F → ι → ℂ) : (Lns).mean (s.along f) = (Pts).mean f := by
  funext i
  apply Complex.ext
  · simp only [along,(mean_coords ..).1]
    exact s.mass (fun x => (f x i).re)
  · simp only [along,(mean_coords ..).2]
    exact s.mass (fun x => (f x i).im)

/-- Separate equal and distinct parameters in the centered inner product. -/
lemma inner (f : Point F → ι → ℂ) (i j : T) :
    (Lns).E (fun w => ip (f (s.atPt w i)) (f (s.atPt w j))) =
    N₂ ((Pts).mean f) + if i = j then var (Pts) f else 0 := by
  by_cases a : i = j
  · rw [if_pos a,a]
    simp only [ip_self,s.single j (fun x => N₂ (f x)),var]
    ring
  rw [if_neg a,add_zero,s.pair i j a (fun x y => ip (f x) (f y))]
  simp only [← Draw.mean_ip,← Draw.ip_mean,ip_self]

/-- Compute the second moment of a raw line mean exactly. -/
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

/-- Bound variance of line means by the chosen reciprocal rate. -/
theorem along_bound (f : Point F → ι → ℂ) :
    var (Lns) (s.along f) ≤ rep * var (Pts) f := by
  rw [var,s.along_second,s.along_mean,rep]
  linarith only [var_nn (Pts) f]

end Slots

end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
