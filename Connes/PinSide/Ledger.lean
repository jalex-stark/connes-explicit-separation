import Connes.PinSide.Entries

/-! Aggregation of both oriented cells and the other 38 tickets per tag. -/
namespace MIPStar.Connes.PinSide

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)
open PinScore

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)
variable (e : Fin l → Fin w)
variable (p : Sheet l w)

noncomputable def detail (d : Draw l w) : ℝ :=
  let k := (s d.1).key
  let x := yes k
  let y := yes d.2
  let u := row d.1
  2 * (p (.inl (e d.1)) u 0 1 + p (.inl (e d.1)) u 1 1) +
    8 * p x u (opp k.2) 0 + 8 * p y u (opp d.2.2) 0 +
    12 * disagrees p x k.2 + 8 * disagrees p y d.2.2

noncomputable def item (d : Draw l w) : ℝ :=
  hit p (label s d) + hit (reverse p) (label s d) + detail s e p d

theorem group_sum (hs : Ready s) (he : Free s e) (d : Draw l w) (h : d ∈ draws s) :
    ((group s e d).map (costAt s p)).sum = detail s e p d := by
  have ht : d.2 ∈ (s d.1).tests := (mem_draws s d).mp h
  have hk := standard s p d.1 (s d.1).key.1 (.inl rfl) (s d.1).key.2 (by simp [sign])
  have ht' := standard s p d.1 d.2.1 (.inr (List.mem_map.mpr ⟨_,ht,rfl⟩))
    d.2.2 (hs.read _ _ ht)
  simp only [group,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    nsmul_eq_mul,detail,yes]
  rw [solo s e p he,hk,ht',diagonal s p _ (s d.1).key.2,diagonal s p _ d.2.2]
  norm_num

theorem join (L : List (Draw l w)) (h : ∀ z ∈ L,
    ((group s e z).map (costAt s p)).sum = detail s e p z) :
    (L.map (hit p ∘ label s)).sum + (L.map (hit (reverse p) ∘ label s)).sum +
      ((L.flatMap (group s e)).map (costAt s p)).sum = (L.map (item s e p)).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have ht := ih fun z t => h z (List.mem_cons_of_mem _ t)
    simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,h d List.mem_cons_self,Function.comp_apply]
    unfold item at *
    linarith only [ht]

attribute [local instance] PinScore.slot_beq in
theorem book (hs : Ready s) (he : Free s e) :
    cost (board s e) p = ((draws s).map (item s e p)).sum := by
  change (∑ x, ∑ y, ((schedule s e).count (x,y) : ℝ) * reject (check s x y) (p x y)) = _
  rw [list_count _ (fun x y => reject (check s x y) (p x y))]
  change ((schedule s e).map (costAt s p)).sum = _
  simp only [schedule,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  rw [direct s p hs,backward s p hs,labels,List.map_map,List.map_map]
  exact join s e p _ (group_sum s e p hs he)

#print axioms group_sum
#print axioms book
end MIPStar.Connes.PinSide
