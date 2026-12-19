import Connes.PinBalance.Turn

/-! Each local cost uses the selected orientation. -/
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
variable (left : Fin l → Bool)
variable (p : Sheet l w)

noncomputable def bill (d : Draw l w) : ℝ := item s e (chargeAt (left d.1) p) d

theorem gather (L : List (Draw l w)) (h : ∀ z ∈ L,
    ((move s e left z).map (loss s p)).sum = detail s e (chargeAt (left z.1) p) z) :
    (L.map (hit p ∘ PinScore.label s)).sum +
      (L.map (hit (reverse p) ∘ PinScore.label s)).sum +
      ((L.flatMap (move s e left)).map (loss s p)).sum = (L.map (bill s e left p)).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    have ht := ih fun z t => h z (List.mem_cons_of_mem _ t)
    simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,h d List.mem_cons_self,Function.comp_apply]
    have eq : bill s e left p d = hit p (PinScore.label s d) +
        hit (reverse p) (PinScore.label s d) + detail s e (chargeAt (left d.1) p) d := by
      rw [two_hits _ _ (left d.1)]
      rfl
    linarith only [ht,eq]

attribute [local instance] PinScore.slot_beq in
theorem ledger (hs : Ready s) (he : Free s e) :
    cost (verifier s e left) p = ((draws s).map (bill s e left p)).sum := by
  change (∑ x, ∑ y, ((list s e left).count (x,y) : ℝ) * reject (lookup s x y) (p x y)) = _
  rw [list_count _ (fun x y => reject (lookup s x y) (p x y))]
  change ((list s e left).map (loss s p)).sum = _
  simp only [list,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  have d : ((touched s).map (fun z => loss s p (edge z))).sum =
      ((labels s).map (hit p)).sum := direct s p hs
  have b : ((touched s).map (fun z => loss s p (edge z).swap)).sum =
      ((labels s).map (hit (reverse p))).sum := backward s p hs
  rw [d,b,labels,List.map_map,List.map_map]
  exact gather s e left p _ (move_sum s e left p hs he)

#print axioms gather
#print axioms ledger
end MIPStar.Connes.PinBalance
