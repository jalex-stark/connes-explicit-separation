import Connes.PinScore.Count
import Connes.Twine.Tally
import Connes.BinaryScore.Mass

/-! Exact loss of the source game as a sum over the specified checks. -/
namespace MIPStar.Connes.PinScore

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

open Square Trit Clip
open BinaryScore (reject cost)

variable {l w : ℕ}
variable (s : Scheme l w)

abbrev Answer (l w : ℕ) := Corr (Fin l) (Fin w) J K

structure Active : Prop where
  separate : Twine.Tally.separate s = true
  relevant : (rules s).all Rule.relevant = true

theorem Active.pairs (h : Active s) : (spec s).pairs = (rules s).map Rule.asks := by
  change (((rules s).filter Rule.relevant).map Rule.asks).dedup = _
  rw [List.filter_eq_self.mpr (List.all_eq_true.mp h.relevant),
    List.dedup_eq_self.mpr (Twine.Tally.unique h.separate)]

theorem Active.accept (h : Active s) {r : Check l w} (e : r ∈ rules s) :
    (spec s).played.V r.x r.y = r.accept := by
  have hm : (r.x,r.y) ∈ (spec s).pairs := by
    rw [h.pairs]
    exact List.mem_map.mpr ⟨r,e,rfl⟩
  funext i j
  apply Bool.eq_iff_iff.mpr
  have a := (spec s).win r.x r.y i j
  change (spec s).played.V r.x r.y i j = true ↔ _ at a
  rw [a,Twine.Tally.tally_at (Twine.Tally.unique h.separate) e]
  exact and_iff_right hm

noncomputable def old (p : Answer l w) (r : Check l w) :=
  reject r.accept (p r.x r.y)

theorem cost_source (h : Active s) (p : Answer l w) :
    cost (spec s).played p = ((rules s).map (old p)).sum := by
  have t : (spec s).pairs.map (spec s).encode = (rules s).map Rule.asks := by
    rw [h.pairs,List.map_map]
    rfl
  unfold cost
  simp only [FiniteSpec.weight,t]
  rw [list_count,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r e
  simp [Function.comp_apply,Rule.asks,h.accept s e,old]

#print axioms Active.pairs
#print axioms Active.accept
#print axioms cost_source
end MIPStar.Connes.PinScore
