import Connes.PinBalance.Compare
import LeanMipstar.Game.Projective

/-! Any finite-dimensional strategy has the same excess-loss lower bound for every split. -/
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
private theorem tags {X : Type} (p : ℝ) (hp : 0 ≤ p) (f g : X → ℝ)
    (L : List X) (h : ∀ x ∈ L, 9/25 * (p + f x) + 2 ≤ g x) :
    9/25 * (L.map f).sum + 2 * (L.length : ℝ) ≤ (L.map g).sum ∧
      (L ≠ [] → 9/25 * (p + (L.map f).sum) + 2 * (L.length : ℝ) ≤ (L.map g).sum) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have h1 := (ih (fun y t => h y (List.mem_cons_of_mem _ t))).1
    have h2 := h x List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact ⟨by linarith only [h1,h2,hp],fun _ => by linarith only [h1,h2]⟩

theorem accumulate (hs : Ready s) (ha : Active s) (he : Free s e) (p : Answer l w) (hp : p.IsProb)
    (q : Sheet l w) (h : ∀ i, ∀ t ∈ (s i).tests,
      9/25 * ( primaryLoss s p i + secondaryLoss p i t) + 2 ≤ bill s e left q (i,t)) :
    9/25 * cost (spec s).played p + 2 * ((draws s).length : ℝ) ≤ cost (verifier s e left) q := by
  rw [cost_source s ha,ledger s e left q hs he,rules,draws]
  induction List.finRange l with
  | nil => simp
  | cons i L ih =>
    have v := (tags _ (primary_nonneg s p hp i) (secondaryLoss p i)
      (fun t => bill s e left q (i,t)) (s i).tests (h i)).2 (hs.present i)
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.length_append,
      List.length_map,Nat.cast_add,sum_row,List.map_map,Function.comp_def] at ih ⊢
    linarith only [v,ih]

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem finite_bound (hs : Ready s) (ha : Active s) (he : Free s e) {δ : ℝ}
    (hq : (game s).qValue ≤ 1-δ) (S : QStrategy (Slot l w) (Slot l w) Bit Bit ι κ) :
    9/25 * (((spec s).pairs.length : ℝ) * δ) + 2 * ((draws s).length : ℝ) ≤
      cost (verifier s e left) S.corr := by
  obtain ⟨I,J',_,_,_,_,T,hT,h⟩ := S.exists_projective
  obtain ⟨g,hg⟩ := pick T s left hs
  rw [← h]
  refine le_trans ?_ (accumulate s e left hs ha he _ (restore T hT s g).corr_isProb T.corr ?_)
  · have hp : (0:ℝ) < (spec s).played.total := by
      rw [FiniteSpec.total]
      exact_mod_cast Clip.positive s
    rw [BinaryScore.cost_eq _ _ (restore T hT s g).corr_isProb hp.ne',FiniteSpec.total]
    have hq' : (spec s).played.winProb (restore T hT s g).corr ≤ 1-δ :=
      ((spec s).played.le_qValue _).trans hq
    gcongr
    linarith only [hq']
  · intro i t ht
    linarith only [row_estimate T hT s e left g i t (hg i t ht)]



#print axioms accumulate
#print axioms finite_bound
end MIPStar.Connes.PinBalance
