import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Dense
import Connes.HalfGap.Game.Risk
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.Uses

/-! The potential controls simultaneous occupancy of two or four slots. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Incidence
open Finset Signal
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open Real

abbrev Base := Fin 826376

lemma cheap : (tests.card:ℝ) < exp 400 := by
  have k : tests.card ≤ Nat.choose 64 2 + Nat.choose 64 4 := by
    refine (card_union_le _ _).trans_eq ?_
    rw [card_powersetCard,card_powersetCard,card_univ,card_slot]
  have g := (show (tests.card:ℝ) ≤ 637392 by
    exact_mod_cast k.trans (show Nat.choose 64 2 + Nat.choose 64 4 ≤ 637392 by decide +kernel))
  have h := sum_le_exp_of_nonneg (x:=400) (by norm_num) 4
  norm_num [sum_range_succ,Nat.factorial] at h
  linarith only [g,h]

lemma control {I : Base → Family} (h : cost I ≤ tests.card) {r : Family} (hr : r ∈ tests) :
    (∑ j, hits r (I j)) ≤ 826376*cap r := by
  have b : charge I r ≤ cost I := single_le_sum
    (f:=charge I) (fun _ _ => (exp_pos _).le) hr
  have g := exp_lt_exp.mp ((b.trans h).trans_lt cheap)
  apply (Nat.cast_le (α:=ℝ)).mp
  push_cast at g ⊢
  linarith only [g]

/-- Incidences shared across all slots of a set. -/
def common {D : Type} [Fintype D] (I : D → Family) (r : Family) :=
  univ.filter fun j => r ⊆ I j

lemma decrease {D : Type} [Fintype D] (I : D → Family) {r s : Family} (e : r ⊆ s) :
    (common I s).card ≤ (common I r).card :=
  card_le_card fun _ ha => mem_filter.mpr ⟨mem_univ _,e.trans (mem_filter.mp ha).2⟩

def number : Index ≃ Base × Slot := Fintype.equivOfCardEq (by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,card_slot])

def allShifts (I : Base → Family) (j : Index) := shift (number j).2 (I (number j).1)

lemma total (I : Base → Family) (r : Family) :
    (common (allShifts I) r).card = ∑ j, hits r (I j) := by
  have e (j : Base) : hits r (I j) =
      ∑ a : Slot, if r ⊆ shift a (I j) then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one,hits]
  have k := number.sum_comp (fun z : Base × Slot => if r ⊆ shift z.2 (I z.1) then (1:ℕ) else 0)
  simp_rw [e]
  rw [Fintype.sum_prod_type] at k
  rw [← k,← sum_filter,sum_const,smul_eq_mul,mul_one]
  rfl

end MIPStar.GapFormal.HalfGap.Incidence
end
