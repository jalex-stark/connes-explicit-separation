import Connes.GapFormal.RimTiny

/-! costpacked.tex. Choose a diagonal working simultaneously for every scalar. -/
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

/-- Positions yielding a specified bit after multiplication by a field element (sec:packed). -/
def occurrences (a : F) (b : ZMod 2) (d : Diag → F) :=
  univ.filter fun i => digit (a*d i) = b

/-- Unequal binary elements are complements (sec:packed). -/
lemma opposite : ∀ a b : ZMod 2, a ≠ b → a = 1-b := by decide

/-- Bound the lower tail for a fixed nonzero multiplier and bit (sec:packed). -/
lemma rare {a : F} (h : a ≠ 0) (b : ZMod 2) :
    (U (Diag → F)).E (fun d => flag ((occurrences a b d).card < 11)) ≤
      30495547996*(1/2)^54 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (tiny.card:ℝ) ≤ 30495547996 by exact_mod_cast tiny_card) (by norm_num))
  apply union tiny _ (fun s d => ∀ i, digit (a*d i) = if i ∈ s then b else 1-b)
  · intro d hd
    refine ⟨occurrences a b d,mem_biUnion.mpr
      ⟨_,mem_range.mpr hd,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,fun i => ?_⟩
    simp only [occurrences,mem_filter,mem_univ,true_and]
    split
    · assumption
    · exact opposite _ _ (by assumption)
  · intro s _
    rw [all (fun i x => digit (a*x) = if i ∈ s then b else 1-b)]
    simp only [digit_mul h,prod_const,card_univ,Fintype.card_fin,le_refl]

/-- Failure of the lower count at some nonzero multiplier for a given bit (sec:packed). -/
def off (b : ZMod 2) (d : Diag → F) :=
  ∃ a : F, a ≠ 0 ∧ (occurrences a b d).card < 11

/-- Bound the chance that a fixed bit has a deficient count (sec:packed). -/
lemma tail (q : Fintype.card F = 2^18) (b : ZMod 2) :
    (U (Diag → F)).E (fun d => flag (off b d)) < 444/1000 := by
  refine lt_of_le_of_lt (union univ (off b)
    (fun a d => a ≠ 0 ∧ (occurrences a b d).card < 11)
    (fun _ ⟨a,h⟩ => ⟨a,mem_univ _,h⟩) (z:=30495547996*(1/2)^54) ?_) ?_
  · intro a _
    by_cases h : a = 0
    · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
      norm_num
    · simp only [and_iff_right h]
      exact rare h b
  · norm_num [q]

/-- Choose one diagonal giving at least eleven copies of each bit for every nonzero multiplier
(sec:packed). -/
theorem balanced (q : Fintype.card F = 2^18) :
    ∃ d : Diag → F, ∀ a : F, a ≠ 0 → ∀ b, 11 ≤ (occurrences a b d).card := by
  obtain ⟨d,x,y⟩ := avoid_both _ _ ((add_lt_add (tail q 0) (tail q 1)).trans (by norm_num))
  refine ⟨d,fun a ha b => le_of_not_gt fun e => ?_⟩
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl|rfl
  · exact x ⟨a,ha,e⟩
  · exact y ⟨a,ha,e⟩

#print axioms balanced
end MIPStar.GapFormal.ScalePrice.Incidence
