import Connes.GapFormal.RollRules

/-! costtranscript.tex prop:correction. Record the final stage of excess degree. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Stage
open Signal (Draw)
open Wire Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F G L : Type} [Field F] [Fintype F]
local notation "Pts" => (Draw.uniform (Wide.V F))
local notation "Par" => (Draw.uniform F)
local notation "Keys" => (Draw.uniform (Report F))

namespace Rules
variable (s : Rules F G) (g : G)

/-- Stages whose true polynomial can exceed the honest degree bound (prop:correction). -/
def large : Finset Step := univ.filter fun j => ∃ z, ¬Degree 68 (s.poly j z g)
/-- Node following the final excessive stage or the initial node if there is none
(prop:correction). -/
def start := if h : (s.large g).Nonempty then ((s.large g).max' h).val+1 else 0
/-- Successful label with at least one excessive stage (prop:correction). -/
def high : Bool := s.ok g && decide (0 < s.start g)

/-- A positive starting index identifies the last excessive stage (prop:correction). -/
lemma latest (k : 0 < s.start g) : ∃ j ∈ s.large g, s.start g = j.val+1 := by
  unfold start at k ⊢
  split
  next h => exact ⟨_,max'_mem _ h,rfl⟩
  next h => rw [dif_neg h] at k; omega

/-- Every excessive stage ends by the starting node (prop:correction). -/
lemma large_le (j : Step) (k : j ∈ s.large g) : j.val+1 ≤ s.start g := by
  have a : (s.large g).Nonempty := ⟨j,k⟩
  rw [start,dif_pos a]
  exact Nat.succ_le_succ (Fin.le_def.mp (le_max' _ _ k))

/-- Stages after the final excessive one satisfy the honest degree bound (prop:correction). -/
lemma short (j : Step) (h : s.start g ≤ j.val) (z : Wide.V F) :
    Degree 68 (s.poly j z g) := by
  by_contra e
  have k := s.large_le g j (mem_filter.mpr ⟨mem_univ _,z,e⟩)
  omega

/-- The last excessive stage becomes low degree at this challenge prefix (prop:correction). -/
def lostHigh (z : Wide.V F) : Prop :=
  s.high g ∧ ∀ j : Step, s.start g = j.val+1 → Degree 68 (s.poly j z g)

/-- Bound the probability of missing the final excessive degree (prop:correction). -/
theorem rare :
    (Pts).E (fun z => if s.lostHigh g z then 1 else 0) ≤
      9/1000*(if s.high g then 1 else 0) := by
  by_cases k : s.high g = true
  · obtain ⟨j,i,l⟩ := s.latest g (of_decide_eq_true (Bool.and_eq_true_iff.mp k).2)
    rw [if_pos k,mul_one]
    refine le_trans ((Pts).mono ?_) (s.hide j g (mem_filter.mp i).2)
    intro z
    by_cases a : s.lostHigh g z
    · rw [if_pos a,if_pos (a.2 j l)]
    rw [if_neg a]
    split <;> norm_num
  simp [lostHigh,k,Draw.const]

#print axioms short
#print axioms rare
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
