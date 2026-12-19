import Connes.PinScore.OldTest
import Connes.PinScore.Book

/-! Decode each source row using the closest available tag vector. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open PinScore

variable {l w : ℕ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) (hS : S.IsProjective)
variable (s : Scheme l w)

noncomputable def marker (i : Fin l) (u : Pin w) :=
  ‖S.toCo.bob (row i) 0 S.toCo.ψ -
    S.toCo.alice (yes u) u.2 (S.toCo.bob (yes (s i).key) (s i).key.2 S.toCo.ψ)‖^2

theorem choice [NeZero l] (hs : Ready s) : ∃ g : Fin l → Pin w,
    ∀ i, ∀ t ∈ (s i).tests, marker S s i (g i) ≤ marker S s i t := by
  have h (i : Fin l) : ∃ z : Pin w,
      ∀ t ∈ (s i).tests, marker S s i z ≤ marker S s i t := by
    obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ (hs.present i)
    obtain ⟨x,_,h⟩ := Finset.exists_min_image ((s i).tests.toFinset)
      (marker S s i) ⟨t,List.mem_toFinset.mpr ht⟩
    exact ⟨x,fun u hu => h u (List.mem_toFinset.mpr hu)⟩
  exact Classical.skolem.mp h

variable (g : Fin l → Pin w)

noncomputable def orient (P : POVM Bit ι) (a : Bit) : POVM Bit ι where
  E b := P.E (Equiv.swap 0 a b)
  posSemidef _ := P.posSemidef _
  sum_eq_one := (Equiv.sum_comp (Equiv.swap 0 a) P.E).trans P.sum_eq_one

noncomputable def delegate : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := match x with
    | .inl y => S.alice (.inl y)
    | .inr i => orient (S.alice (yes (g i))) (g i).2
  bob := S.bob

include hS in
theorem delegated : (delegate S g).IsProjective := by
  refine ⟨?_,hS.2⟩
  intro x a
  rcases x with y | i
  · exact hS.1 (.inl y) a
  · exact hS.1 (yes (g i)) (Equiv.swap 0 (g i).2 a)

theorem use_tag (i : Fin l) :
    (delegate S g).toCo.alice (row i) 0 = S.toCo.alice (yes (g i)) (g i).2 := by
  simp [QStrategy.toCo,delegate,row,orient]

#print axioms choice
#print axioms delegated
#print axioms use_tag
end MIPStar.Connes.PinSide
