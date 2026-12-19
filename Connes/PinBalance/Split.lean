import Connes.PinBalance.Setup
import Connes.PinBalance.Restrict

/-! An arbitrary bijection selects the row questions assigned to each player. -/
namespace MIPStar.Connes.PinBalance

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)
open PinScore
open PinSide

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)

variable {k m : ℕ} (σ : (Fin k ⊕ Fin m) ≃ Fin l)

def side (i : Fin l) := match σ.symm i with
  | .inl _ => true
  | .inr _ => false

def inclL : Slot k w → Slot l w
  | .inl y => .inl y
  | .inr i => .inr (σ (.inl i))

def inclR : Slot m w → Slot l w
  | .inl y => .inl y
  | .inr j => .inr (σ (.inr j))

theorem left_injective : Function.Injective (inclL (w:=w) σ) := by
  intro x y h
  cases x <;> cases y <;> simp [inclL] at h ⊢ <;> assumption

theorem right_injective : Function.Injective (inclR (w:=w) σ) := by
  intro x y h
  cases x <;> cases y <;> simp [inclR] at h ⊢ <;> assumption

theorem standard (d : Draw l w) {x y : Slot l w} (hx : (x,y) ∈ group s e d) :
    (turn (side σ d.1) (x,y)).1 ∈ Set.range (inclL σ) ∧
      (turn (side σ d.1) (x,y)).2 ∈ Set.range (inclR σ) := by
  rcases x with x|j
  case inr => simp [group,yes] at hx
  rcases y with y|i
  · unfold turn
    split
    · exact ⟨⟨.inl y,rfl⟩,⟨.inl x,rfl⟩⟩
    · exact ⟨⟨.inl x,rfl⟩,⟨.inl y,rfl⟩⟩
  have hi : i = d.1 := by
    simp [group,yes,row] at hx
    tauto
  subst i
  rcases h : σ.symm d.1 with a|b
  · have t : σ (.inl a) = d.1 := by rw [← h,σ.apply_symm_apply]
    simp only [side,h,turn,if_true]
    exact ⟨⟨.inr a,congrArg Sum.inr t⟩,⟨.inl x,rfl⟩⟩
  · have t : σ (.inr b) = d.1 := by rw [← h,σ.apply_symm_apply]
    simp only [side,h,turn,Bool.false_eq_true,if_false]
    exact ⟨⟨.inl x,rfl⟩,⟨.inr b,congrArg Sum.inr t⟩⟩

attribute [local instance] PinScore.slot_beq in
theorem supported : Support (verifier s e (side σ)) (inclL σ) (inclR σ) := by
  refine ⟨left_injective σ,right_injective σ,fun x y h => ?_⟩
  have hi : (x,y) ∈ list s e (side σ) := by
    by_contra hx
    apply h
    change ((list s e (side σ)).count (x,y) : ℝ) = 0
    rw [List.count_eq_zero_of_not_mem hx,Nat.cast_zero]
  rcases List.mem_append.mp hi with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨z,_,hz⟩ := List.mem_map.mp h
      exact ⟨⟨.inl z.1,(Prod.mk.inj hz).1⟩,⟨.inl z.2,(Prod.mk.inj hz).2⟩⟩
    · obtain ⟨z,_,hz⟩ := List.mem_map.mp h
      exact ⟨⟨.inl z.2,(Prod.mk.inj hz).1⟩,⟨.inl z.1,(Prod.mk.inj hz).2⟩⟩
  · obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨u,v⟩,hu,ht⟩ := List.mem_map.mp hd
    have p := standard s e σ d hu
    rw [ht] at p
    exact p

#print axioms standard
#print axioms supported
end MIPStar.Connes.PinBalance
