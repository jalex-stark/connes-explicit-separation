import Connes.Dinur.BridgeHybrid.Consistent

/-!
The concrete comparison rules used by the closed trial. S and T denote
full strings, X and Y the designated parts, and U and V old answer types.
Every readout can be a function of a larger encoded answer.
-/
noncomputable section
namespace MIPStar.Connes.Dinur.BridgeHybrid
open MIPStar.Connes.Dinur.Bridge MIPStar.Connes.Dinur.BridgeJoin

structure Closed (A B X Y U V S T C : Type) where
  first : S → X
  last : T → Y
  row1 : A → S × U
  col1 : B → S × U
  row2 : A → T × V
  col2 : B → T × V
  row4 : A → X × Y × U
  col4 : B → X × Y × V
  left : X → Y → U → C
  right : X → Y → V → C

variable {A B X Y U V S T C : Type}

theorem mismatch_false [DecidableEq S] {a b : S} : mismatch a b = false ↔ a = b := by
  simp [mismatch]

theorem mismatch_not_test [DecidableEq S] (a b : S) (test : Bool)
    (h : test = true ↔ a = b) : mismatch a b = !test := by
  cases test
  · have hn : a ≠ b := fun he => by cases h.mpr he
    simp [mismatch, hn]
  · simp [mismatch, h.mp rfl]

/-- Additional comparison conditions may enlarge any of the five bad events. -/
theorem Hybrid.Checks.mono {D : Hybrid A B S T}
    {c11 c22 c41 c24 c44 d11 d22 d41 d24 d44 : A → B → Bool}
    (h : D.Checks c11 c22 c41 c24 c44)
    (h11 : ∀ a b, c11 a b = true → d11 a b = true)
    (h22 : ∀ a b, c22 a b = true → d22 a b = true)
    (h41 : ∀ a b, c41 a b = true → d41 a b = true)
    (h24 : ∀ a b, c24 a b = true → d24 a b = true)
    (h44 : ∀ a b, c44 a b = true → d44 a b = true) :
    D.Checks d11 d22 d41 d24 d44 :=
  ⟨fun a b he => h41 a b (h.h41 a b he), fun a b he => h11 a b (h.h11 a b he),
    fun a b he => h24 a b (h.h24 a b he), fun a b he => h22 a b (h.h22 a b he),
    fun a b he => h44 a b (h.h44 a b he)⟩

namespace Closed

variable (D : Closed A B X Y U V S T C) [DecidableEq C]

def hybrid : Hybrid A B (X × U) (Y × V) where
  l1 a := (D.first (D.row1 a).1, (D.row1 a).2)
  l4 a := ((D.row4 a).1, (D.row4 a).2.2)
  copy1 b := (D.first (D.col1 b).1, (D.col1 b).2)
  r2 b := (D.last (D.col2 b).1, (D.col2 b).2)
  r4 b := ((D.col4 b).2.1, (D.col4 b).2.2)
  copy2 a := (D.last (D.row2 a).1, (D.row2 a).2)
  oldBad u v := mismatch (D.left u.1 v.1 u.2) (D.right u.1 v.1 v.2)

def left44 (a : A) : X × Y × C :=
  ((D.row4 a).1, (D.row4 a).2.1,
    D.left (D.row4 a).1 (D.row4 a).2.1 (D.row4 a).2.2)

def right44 (b : B) : X × Y × C :=
  ((D.col4 b).1, (D.col4 b).2.1,
    D.right (D.col4 b).1 (D.col4 b).2.1 (D.col4 b).2.2)

/-- Match the exact Boolean complement of the old game's data-cell win. -/
theorem loss12_eq (W : X → Y → U → V → Bool)
    (hw : ∀ x y u v, W x y u v = true ↔ D.left x y u = D.right x y v) :
    D.hybrid.loss12 = (fun a b =>
      !(W (D.first (D.row1 a).1) (D.last (D.col2 b).1) (D.row1 a).2 (D.col2 b).2)) := by
  funext a b
  exact mismatch_not_test _ _ _ (hw _ _ _ _)

variable [DecidableEq X] [DecidableEq Y]

def c44 (a : A) (b : B) := mismatch (D.left44 a) (D.right44 b)

/-- Inconsistent strings already fail. With consistent strings the old
comparison uses exactly the designated subanswers. -/
theorem c44_pass_iff (a : A) (b : B) :
    D.c44 a b = false ↔ (D.row4 a).1 = (D.col4 b).1 ∧
      (D.row4 a).2.1 = (D.col4 b).2.1 ∧ D.hybrid.loss44 a b = false := by
  simp only [c44, mismatch_false, left44, right44, Prod.mk.injEq, Hybrid.loss44, hybrid]
  constructor
  · rintro ⟨hs,ht,hw⟩
    refine ⟨hs, ht, ?_⟩
    rw [← hs, ← ht] at hw
    rw [← ht]
    exact hw
  · rintro ⟨hs,ht,hw⟩
    refine ⟨hs, ht, ?_⟩
    rw [← ht] at hw
    rw [← hs, ← ht]
    exact hw

variable [DecidableEq U] [DecidableEq V] [DecidableEq S] [DecidableEq T]

def c11 (a : A) (b : B) := mismatch (D.row1 a) (D.col1 b)
def c22 (a : A) (b : B) := mismatch (D.row2 a) (D.col2 b)
def c41 (a : A) (b : B) := mismatch (D.hybrid.l4 a) (D.hybrid.copy1 b)
def c24 (a : A) (b : B) := mismatch (D.hybrid.copy2 a) (D.hybrid.r4 b)

theorem checks : D.hybrid.Checks D.c11 D.c22 D.c41 D.c24 D.c44 := by
  apply Hybrid.checks_of_pass
  · exact fun _ _ h => mismatch_false.mp h
  · intro a b h
    have he : D.row1 a = D.col1 b := mismatch_false.mp h
    simp only [hybrid, he]
  · exact fun _ _ h => mismatch_false.mp h
  · intro a b h
    have he : D.row2 a = D.col2 b := mismatch_false.mp h
    simp only [hybrid, he]
  · exact fun a b h => ((D.c44_pass_iff a b).mp h).2.2

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype B] [Fintype X] [Fintype Y] [Fintype U] [Fintype V]

theorem consistent_win (W : X → Y → U → V → Bool)
    (hw : ∀ x y u v, W x y u v = true ↔ D.left x y u = D.right x y v)
    (v : ι × κ → ℂ) (P1 P2 P4 : Projectors A ι) (Q1 Q2 Q4 : Projectors B κ) :
    Real.sqrt (event v P1 Q2 (fun a b =>
      !(W (D.first (D.row1 a).1) (D.last (D.col2 b).1) (D.row1 a).2 (D.col2 b).2))) ≤
      Real.sqrt (event v P4 Q4 D.c44) + Real.sqrt 2 *
        (Real.sqrt (event v P4 Q1 D.c41) + Real.sqrt (event v P1 Q1 D.c11) +
         Real.sqrt (event v P2 Q4 D.c24) + Real.sqrt (event v P2 Q2 D.c22)) := by
  rw [← D.loss12_eq W hw]
  exact consistent v P1 P2 P4 Q1 Q2 Q4 D.hybrid D.checks

end Closed

#print axioms Hybrid.Checks.mono
#print axioms Closed.loss12_eq
#print axioms Closed.c44_pass_iff
#print axioms Closed.checks
#print axioms Closed.consistent_win

end MIPStar.Connes.Dinur.BridgeHybrid
