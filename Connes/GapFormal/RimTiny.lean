import Connes.GapFormal.RimVectors

/-! costpacked.tex. Binomial tail and exact one-word balance. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable {F : Type} [Field F] [Fintype F] [CharP F 2]
local notation "U" => Draw.uniform

/-- Words with at most ten exceptional slots (sec:packed). -/
def tiny := (range 11).biUnion (fun i => powersetCard i (univ : Finset Diag))

/-- Count the subsets of a 54-position diagonal of size below eleven (sec:packed). -/
lemma tiny_card : tiny.card ≤ 30495547996 := by
  apply card_biUnion_le.trans
  simp only [card_powersetCard,card_univ,Fintype.card_fin]
  apply le_trans (b:=∑ i ∈ range 11,
    Nat.factorial 54 / (Nat.factorial i * Nat.factorial (54-i)))
  · refine (sum_congr rfl fun i hi => Nat.choose_eq_factorial_div_factorial ?_).le
    rw [mem_range] at hi
    omega
  · simp only [sum_range_succ,sum_range_zero]
    decide +kernel

/-- The fixed nonzero binary coordinate of the field (sec:packed). -/
def digit (x : F) : ZMod 2 := (exists_coordinate F).choose x

/-- A nonzero field multiplier preserves the balance of the chosen bit (sec:packed). -/
lemma digit_mul {a : F} (h : a ≠ 0) (b : ZMod 2) :
    (U F).E (fun d => flag (digit (a*d) = b)) = 1/2 := by
  have hs : Function.Surjective (fun d => digit (a*d)) := by
    intro i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with hi|hi
    · exact ⟨0,by simp [digit,hi]⟩
    · exact ⟨a⁻¹,by simp [digit,hi,h,(exists_coordinate F).choose_spec]⟩
  have ht (x y : F) : digit (a*(x+y)) = digit (a*x)+digit (a*y) := by
    rw [mul_add,digit,digit,digit,map_add]
  rw [Lists.push _ ht hs (fun t => flag (t = b))]
  simp [Draw.E,Draw.uniform,ZMod.card,flag]

#print axioms tiny_card
#print axioms digit_mul
end MIPStar.GapFormal.ScalePrice.Incidence
