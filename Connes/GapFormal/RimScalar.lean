import Connes.GapFormal.RimConditional

/-! costpacked.tex. Exact phase average over nonzero field scalars. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

open Module Connes.Dinur Connes.Dinur.BridgePath
variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)
variable [CharP F 2]

omit [CharP F 2] in
/-- Sum over nonzero field elements by removing the zero term (sec:packed). -/
lemma units_total (f : F → ℝ) :
    ∑ a : Fˣ, f a.val = (∑ a, f a) - f 0 := by
  rw [eq_sub_iff_add_eq,← Fintype.sum_subtype_add_sum_subtype (fun a : F => a ≠ 0) f]
  letI : Unique {a : F // ¬a ≠ 0} :=
    ⟨⟨⟨0,not_not.mpr rfl⟩⟩,fun a => Subtype.ext (not_not.mp a.property)⟩
  rw [Fintype.sum_unique (fun i : {a : F // ¬a ≠ 0} => f i.val)]
  exact congrArg (· + f 0) ((unitsEquivNeZero (G₀:=F)).sum_comp (fun t => f t.val))

/-- Compute the mean phase of the nonzero multiples of a nonzero field element (sec:packed). -/
lemma units_mean (q : Fintype.card F = 2^18) {x : F} (h : x ≠ 0) :
    (U Fˣ).E (fun a => phase (a.val*x)) = -(1/262143) := by
  let l := (LinearMap.id (R:=F) (M:=F)).smulRight x
  have n : l ≠ 0 := fun e => h (by simpa [l] using DFunLike.congr_fun e 1)
  have k : (∑ a, phase (a*x)) = 0 := by
    change ∑ a, phase (l a) = _
    rw [phase_sum,BridgeFourier.bit_false n,mul_zero]
  simp only [Draw.E,Draw.uniform,← mul_sum,Fintype.card_units,q]
  rw [units_total (fun a => phase (a*x)),k,zero_mul,phase_zero]
  norm_num

/-- Bound the probability of a specified phase event over nonzero multipliers (sec:packed). -/
lemma unit_price (q : Fintype.card F = 2^18) (x : F) :
    (U Fˣ).E (fun a => flag (digit (a.val*x) ≠ 0)) ≤ 262144/(2*262143) := by
  have z (y : F) : flag (digit y ≠ 0) = (1-phase y)*(1/2) := by
    change flag (digit y ≠ 0) = (1-bsign (digit y))*(1/2)
    by_cases e : digit y = 0 <;> norm_num [e,flag,bsign]
  simp only [z,Draw.scale',Draw.sub,Draw.const]
  by_cases h : x = 0
  · norm_num [h,phase_zero,Draw.const]
  · rw [units_mean q h]; norm_num

#print axioms units_mean
#print axioms unit_price
end MIPStar.GapFormal.ScalePrice.Incidence
