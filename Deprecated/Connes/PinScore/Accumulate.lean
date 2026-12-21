import Deprecated.Connes.PinScore.Rows
import Deprecated.Connes.PinScore.Book
import Deprecated.Connes.Twine.ShortData

/-! Every row has at least one tag, so a primary loss is always covered. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable [NeZero l] (s : Scheme l w)

private theorem tags {X : Type} (p : ℝ) (hp : 0 ≤ p) (f g : X → ℝ)
    (L : List X) (h : ∀ x ∈ L, p + f x + 1 ≤ g x) :
    (L.map f).sum + (L.length : ℝ) ≤ (L.map g).sum ∧
      (L ≠ [] → p + (L.map f).sum + (L.length : ℝ) ≤ (L.map g).sum) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := (ih (fun y t => h y (List.mem_cons_of_mem _ t))).1
    have h2 := h x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [h1,h2,hp],fun _ => by linarith only [h1,h2]⟩

theorem accumulate (hs : Ready s) (ha : Active s) (p : Answer l w) (hp : p.IsProb)
    (q : Sheet l w) (h : ∀ i t, primaryLoss s p i + secondaryLoss p i t + 1 ≤ charge s q (i,t)) :
    cost (spec s).played p + ((draws s).length : ℝ) ≤ cost (one s) q := by
  rw [cost_source s ha,cost_one s q hs,rules,draws]
  induction List.finRange l with
  | nil => simp
  | cons i L ih =>
    have v := (tags _ (primary_nonneg s p hp i) (secondaryLoss p i)
      (fun t => charge s q (i,t)) (s i).tests (fun t _ => h i t)).2 (hs.present i)
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_append,
      List.length_map,Nat.cast_add,sum_row,List.map_map,Function.comp_def] at ih ⊢
    linarith only [v,ih]

end MIPStar.Connes.PinScore
