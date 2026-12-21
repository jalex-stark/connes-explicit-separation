import Connes.Phase3Small.TideBound
import Connes.Phase3Small.TidePins
import Connes.Phase3Small.CoastCost
import Connes.Phase3Small.GrainLinks
import Connes.Phase3Small.LarkClosed
import Connes.Phase3Small.QuillClosed
import Connes.Phase3Weft.Billed

/-! The relay comparisons expensive enough to affect the final budget
use at most two left labels. Group all rejected right replies for each
such label before estimating it. -/
namespace MIPStar.Connes.Phase3Small.Drift
open Square Matrix Finset Weft AltPort
open Mux (coarse_sq Meter)
variable {n m l t d k : ℕ} {w : Mask} (r : w.p.Centers)
    (s : Relay l t) (o : Play l t)

def Cheap (x : Fin l) (y : Fin t) : Prop :=
  Coast.cost (w:=w) r s x y ≤ 430000 ∨ ∀ a, (s.row x y a).val < 2

instance (x : Fin l) (y : Fin t) : Decidable (Cheap (w:=w) r s x y) := by
  unfold Cheap; infer_instance

def Checked := ∀ x, (o.choices x).all (fun y => decide (Cheap (w:=w) r s x y)) = true

noncomputable section
variable {r s o} {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board o) T δ)
    (h : s.Valid w o) (paid : Coast.Paid (w:=w) r s o 600000)
    (chk : Checked (w:=w) r s o)

def ban {α : Type} [DecidableEq α] (V : I → I → Bool) (f : I → α) (v : α) (j : I) : Bool :=
  decide (∃ i, f i = v ∧ V i j = false)

theorem group (A : Meter I d) (B : Meter I k) (T : Rect d k)
    (V : I → I → Bool) (f : I → I) :
    (∑ a, ∑ b, if V a b then 0 else size (A.P a*T*B.P b)^2) ≤
    ∑ v, size ((A.post f).P v*T*(B.post (ban V f v)).P true)^2 := by
  simp_rw [coarse_sq]
  rw [sum_comm (f:=fun v a => ∑ b,
    if f a = v ∧ ban V f v b = true then size (A.P a*T*B.P b)^2 else 0)]
  apply sum_le_sum
  intro a _
  rw [sum_comm (f:=fun v b =>
    if f a = v ∧ ban V f v b = true then size (A.P a*T*B.P b)^2 else 0)]
  apply sum_le_sum
  intro b _
  refine le_trans ?_ (single_le_sum (f:=fun v =>
    if f a = v ∧ ban V f v b = true then size (A.P a*T*B.P b)^2 else 0)
    (fun _ _ => ite_nonneg (sq_nonneg _) le_rfl) (mem_univ (f a)))
  by_cases e : V a b = true
  · rw [if_pos e]; exact ite_nonneg (sq_nonneg _) le_rfl
  · have j : ban V f (f a) b = true := decide_eq_true ⟨a,rfl,Bool.eq_false_iff.mpr e⟩
    simp [e,j]

include h

end
end MIPStar.Connes.Phase3Small.Drift
