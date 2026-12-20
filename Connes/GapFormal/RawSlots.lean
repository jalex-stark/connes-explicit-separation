import Connes.GapFormal.RawAverage

/-! costlines.tex. Full random parameterized lines, with a padded point and scalar alphabet. -/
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
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

/-- The incidence law. The prompt can depend on the slot. This allows a line measurement followed
by a single coarse graining at its requested parameter (sec:planes). -/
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

/-- An instrument is obtained by reading a single projective line measurement (sec:planes). -/
structure Probe (s : Slots e L T) (M : Instruments F ι) (B : Type) [Fintype B] where
  Q : L → Projectors B ι
  read : L → T → B → F
  observed : ∀ w i, (scan e M).P (s.atPt w i) (s.prompt w i) =
    HS.coarse (Q w) (read w i)
  collision : ∀ w, HS.Collision (Par) (read w) err

namespace Slots

include s in
omit [DecidableEq F] in
/-- A single parameter has uniform mass one over 262144 (sec:planes). -/
lemma diagonal [DecidableEq T] (i : T) (x : ℝ) :
    (Par).E (fun j => if i = j then x else 0) = 1/262144*x := by
  simp only [Draw.uniform,Draw.E,← Finset.mul_sum,sum_ite_eq,mem_univ,if_true]
  rw [s.size]
  norm_num

omit [DecidableEq F] in
/-- Sampling a raw line and parameter gives the uniform point law (sec:planes). -/
lemma mass (g : Point F → ℝ) :
    (Lns).E (fun w => (Par).E fun i => g (s.atPt w i)) = (Pts).E g := by
  rw [Draw.flip]
  simp only [s.single,Draw.const]

end Slots

#print axioms Slots.mass
#print axioms Slots.diagonal
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
