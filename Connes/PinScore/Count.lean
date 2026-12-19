import Connes.PinScore.Setup

/-! Weighted sums of finite question lists, with or without repeated entries. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false


variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem list_count {X Y : Type} [Fintype X] [Fintype Y] [BEq X] [BEq Y]
    [LawfulBEq X] [LawfulBEq Y] (L : List (X × Y)) (f : X → Y → ℝ) :
    (∑ x, ∑ y, (L.count (x,y) : ℝ) * f x y) = (L.map fun z => f z.1 z.2).sum := by
  classical
  induction L with
  | nil => simp
  | cons z L ih =>
    rcases z with ⟨x,y⟩
    simp only [List.count_cons, beq_iff_eq,Prod.mk.injEq,Nat.cast_add,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero,add_mul,Finset.sum_add_distrib,
      List.map_cons,List.sum_cons,ih]
    simp [ite_mul,ite_and,add_comm]

theorem once {Z : Type} [Fintype Z] [BEq Z] [LawfulBEq Z]
    (L : List Z) (h : L.Nodup) (f : Z → ℝ) :
    (∑ x, if x ∈ L then f x else 0) = (L.map f).sum := by
  classical
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter (fun x => x ∈ L)) = L.toFinset := by
    ext
    simp
  rw [he]
  exact List.sum_toFinset f h

theorem indicator_count (L : List X) (h : L.Nodup) (x : X) : L.count x =
    if x ∈ L then 1 else 0 := by
  split
  next hx => exact List.count_eq_one_of_mem h hx
  next hx => exact List.count_eq_zero_of_not_mem hx

#print axioms list_count
#print axioms once
#print axioms indicator_count
end MIPStar.Connes.PinScore
