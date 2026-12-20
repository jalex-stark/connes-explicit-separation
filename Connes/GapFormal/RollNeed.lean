import Connes.GapFormal.RollDate

/-! costtranscript.tex. Incoming events depend only on the prefix and the prior claim. -/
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

/-- Require a correction for an incoming wrong claim or the final excessive stage (sec:sums). -/
def need (j : Step) (z : Wide.V F) (x : F) : Prop :=
  s.ok g ∧ ((s.start g ≤ j.val ∧ s.y z j.castSucc g ≠ x) ∨
    (s.start g = j.val+1 ∧ ¬ Degree 68 (s.poly j z g)))

/-- A needed correction followed by a correct outgoing claim (sec:sums). -/
def edge (j : Step) (z : Wide.V F) (b : F × F) : Prop :=
  s.need g j z b.1 ∧ s.y z j.succ g = b.2

/-- A successful label accompanied by a wrong node claim (sec:sums). -/
def bad (z : Wide.V F) (a : Chain F) (i : Node) : Prop :=
  s.ok g ∧ s.y z i g ≠ a.1 i

/-- The need for correction is independent of the current challenge (sec:sums). -/
lemma before (j : Step) (z : Wide.V F) (x t : F) :
    s.need g j (Function.update z j t) x = s.need g j z x := by
  simp only [need,s.input,s.same]

/-- A needed correction without a correcting edge leaves a wrong outgoing claim (sec:sums). -/
lemma later (j : Step) (z : Wide.V F) (a : Chain F)
    (h : s.need g j z (a.1 j.castSucc)) (k : ¬s.edge g j z (triple j a).1) :
    s.start g ≤ j.succ.val ∧ s.bad g z a j.succ := by
  refine ⟨?_,h.1,fun e => k ⟨h,e⟩⟩
  rcases h.2 with b|b <;> simp only [Fin.val_succ] <;> omega

/-- Detect either a false terminal claim or a correcting edge (sec:sums). -/
def stop (z : Wide.V F) (a : Chain F) : Prop :=
  s.bad g z a (Fin.last 153) ∨ ∃ j, s.edge g j z (triple j a).1

/-- A wrong claim after the starting node forces a terminal error or correction (sec:sums). -/
lemma persist (z : Wide.V F) (a : Chain F) (i : Node)
    (w : s.start g ≤ i.val) (b : s.bad g z a i) : s.stop g z a := by
  induction i using Fin.reverseInduction with
  | last => exact Or.inl b
  | cast j ih =>
    have h : s.need g j z (a.1 j.castSucc) := ⟨b.1,Or.inl ⟨w,b.2⟩⟩
    by_cases k : s.edge g j z (triple j a).1
    · exact Or.inr ⟨j,k⟩
    exact (s.later g j z a h k).elim ih

/-- Every required correction leads to a detected event (sec:sums). -/
theorem cover (z : Wide.V F) (a : Chain F) (j : Step)
    (h : s.need g j z (a.1 j.castSucc)) : s.stop g z a := by
  by_cases k : s.edge g j z (triple j a).1
  · exact Or.inr ⟨j,k⟩
  exact (s.later g j z a h k).elim (s.persist g z a j.succ)

/-- Excess degree forces detection unless specialization hides it (sec:sums). -/
theorem cover_high (z : Wide.V F) (a : Chain F) (h : s.high g) :
    s.stop g z a ∨ s.lostHigh g z := by
  by_cases k : s.lostHigh g z
  · exact Or.inr k
  have t : ¬∀ j : Step, s.start g = j.val+1 → Degree 68 (s.poly j z g) := fun i => k ⟨h,i⟩
  push_neg at t
  obtain ⟨j,e,v⟩ := t
  exact Or.inl (s.cover g z a j ⟨(Bool.and_eq_true_iff.mp h).1,Or.inr ⟨e,v⟩⟩)

/-- A false initial claim forces detection except for a hidden degree drop (sec:sums). -/
theorem cover_first (z : Wide.V F) (a : Chain F) (h : s.bad g z a 0) :
    s.stop g z a ∨ s.lostHigh g z := by
  by_cases k : 0 < s.start g
  · exact s.cover_high g z a (by simp [high,h.1,k])
  exact Or.inl (s.persist g z a 0 (Nat.le_of_not_gt k) h)

#print axioms cover
#print axioms cover_high
#print axioms cover_first
end Rules
end MIPStar.GapFormal.ScalePrice.First.Stage
