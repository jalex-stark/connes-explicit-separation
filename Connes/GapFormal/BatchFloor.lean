import Connes.GapFormal.BatchReadout

/-! Dinur/paper/costreuse.tex. Average over the actual tag law
only after summing out the report, retaining the pair domination. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

namespace Scan
variable [DecidableEq ι] (S : Scan F ι) (u : ι → ℂ)
  (f : Fin 12 → Point F) (k : Fin 12 → FunctionSet F) (Q : Projectors Digest ι)
local notation "U₁₂" => (Draw.uniform (Fin 12))

variable (x y : Point F)
/-- Leakage before hashing, averaged over the first private line (sec:reuse). -/
def original := (S.lines x).E fun w => leak (S.P x w) (S.M y) u
/-- Leakage after applying the two slot hashes (sec:reuse). -/
def hashed (a b : FunctionSet F) :=
  (S.lines x).E fun w => leak (HS.coarse (S.P x w) a) (localPOVM (S.M y) b) u

/-- Expand the bill as an average over two uniform slot indices (sec:reuse). -/
lemma expand :
    S.debt u f k = (U₁₂).E fun i => (U₁₂).E fun j =>
      if i = j then 0 else S.hashed u (f i) (f j) (k i) (k j) := by
  simp only [debt,bill,hidden,Draw.bind_E,Draw.map_E]
  refine Draw.cong _ fun i => ?_
  rw [Draw.flip]
  refine Draw.cong _ fun j => ?_
  by_cases h : i = j
  · simp only [if_pos h,Draw.const]
  simp only [if_neg h]; rfl

/-- Retain the cubic collision discount when removing the hashes (sec:reuse). -/
lemma lower (m : Masks F) :
    (1-chi)^3*S.original u x y ≤ m.coupled.E (fun z => S.hashed u x y z.1 z.2) := by
  rw [original,← Draw.scale]
  unfold hashed
  rw [Draw.flip]
  exact Draw.mono _ fun w => merged u _ _ m

variable [Field F] (b : Codes.Bundle F)
local notation "Pts" => (Draw.uniform (Point F))
open Curve

/-- Combine the distinct slot probability, pair bound and hash discount (sec:reuse). -/
def denominator := (11/12)*Prism.factor*(1-chi)^3

/-- The quadratic form of the original operator M = Q_L + D(C) (sec:reuse). -/
def amount := (Pts).E fun z => (Pts).E fun t => S.original u z t

/-- Average the bill under the actual batch law (sec:reuse). -/
def due := (bunch F b.law).E fun t => S.debt u (member b.slots t) (b.hash t.2.2)

/-- The batch bill covers the discounted original leakage (sec:reuse). -/
theorem floor (m : Masks F) (h : m.Fits b) :
    denominator*S.amount u ≤ S.due u b := by
  have e := pair_floor b m h (S.hashed u)
    (fun _ _ _ _ => Draw.nn _ fun _ => leak_nn ..)
  simp only [due,expand]
  refine le_trans ?_ e
  rw [denominator,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num [Prism.factor])
  simp only [amount,← Draw.scale]
  exact Draw.mono _ fun z => Draw.mono _ fun t => S.lower u z t m

#print axioms expand
#print axioms floor
end Scan
end Leakage
end MIPStar.GapFormal.ScalePrice
