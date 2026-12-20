import Connes.GapFormal.DecodeMeans

/-! costrank.tex. Mass under deterministic observation. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill


variable (p : Draw B) (φ : B → A)

/-- The expected indicator of an observed atom is its image probability (sec:directions). -/
lemma atom_mean (a : A) : p.E (fun i => if φ i = a then 1 else 0) = (p.map φ).w a := by
  simp only [Draw.E,Draw.map,Signal.push,mul_ite,mul_one,mul_zero]

omit [Fintype A] in
/-- The expected indicator of an atom is its original probability (sec:directions). -/
lemma atom_self (i : B) : p.E (fun j => if j = i then 1 else 0) = p.w i := by
  simp [Draw.E]

/-- A single input atom is no larger than its image atom (sec:directions). -/
lemma atom_le (i : B) : p.w i ≤ (p.map φ).w (φ i) := by
  rw [← atom_mean,← atom_self p i]
  apply p.mono
  intro j
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h]; split <;> norm_num

omit [Fintype A] in
/-- Expected weight of a sampled atom is the collision mass (sec:directions). -/
lemma atom_mass : p.E p.w = mass p.w := by simp only [Draw.E,mass,pow_two]

/-- Compute image collision mass by sampling an original atom (sec:directions). -/
lemma map_mass : mass (p.map φ).w = p.E (fun i => (p.map φ).w (φ i)) := by
  rw [← atom_mass,p.map_E]

/-- A deterministic observation cannot decrease collision mass (sec:directions). -/
lemma excess_pos : 0 ≤ mass (p.map φ).w - mass p.w := by
  rw [map_mass,← atom_mass p]
  exact sub_nonneg.mpr (p.mono (atom_le p φ))

#print axioms excess_pos
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
