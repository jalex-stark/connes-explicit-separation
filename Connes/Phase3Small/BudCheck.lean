import Connes.Phase3Small.BudLoss

namespace MIPStar.Connes.Phase3Small.Bud
open Sprig (Job Cut cut)
open Square Matrix Weft
open Win (sign)
open Double (Slot)
open Harbor (Rates alice bob hitCost matchCost)
open Tide (plain slim slim_proj part_sign)
open Mux (Meter)
variable {n m l t d k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (m+t)) (u : Layout n l t) (c : Board n m)

variable (j : Job l m t)

def Tested : Prop :=
  Fern.Link (w:=w) s u c j.control j.sample j.root j.level j.active ∧
  Feather.Same (w:=w) s u c j.witness j.replacement j.axis 1 ∧
  Cut (w:=w) s u c j.witness j.sample j.axis j.active ∧
  matchCost (w:=w) τ r j.control j.sample ≤ 130000 ∧
  matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y j.replacement) ≤ 220000 ∧
  283*hitCost (w:=w) τ r (s.p.x j.witness) j.sample ≤ 24000*2000

instance : Decidable (Tested (w:=w) τ r s u c j) := by unfold Tested; infer_instance

noncomputable section
variable {τ r s u c j} {T : Rect d k} {δ : ℝ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

theorem pass (z : Tested (w:=w) τ r s u c j) :
    Signal (alice D j.witness) j.axis (plain (D.b j.sample)) (bob D j.replacement) j.active T δ := by
  obtain ⟨f,g,h,k,l,y⟩ := z
  have A : (matchCost (w:=w) τ r j.control j.sample : ℝ) ≤ 130000 := by exact_mod_cast k
  have B : (matchCost (w:=w) τ r (s.p.x j.witness) (s.p.y j.replacement) : ℝ) ≤ 220000 := by
    exact_mod_cast l
  have C : 283*(hitCost (w:=w) τ r (s.p.x j.witness) j.sample : ℝ) ≤ 24000*2000 :=
    by exact_mod_cast y
  refine signal (plain (D.a j.control)) _ _ _ j.root _ j.level _ D.nonneg ?_ ?_ ?_
  · exact (Fern.link D _ _ _ _ _ f).mono (by linarith only [mul_le_mul_of_nonneg_right A D.nonneg])
  · exact (Harbor.same D _ _ _ _ g).mono (by linarith only [mul_le_mul_of_nonneg_right B D.nonneg])
  · have p := cut D _ _ _ _ h
    simp only [slim_proj] at p
    exact p.mono (by linarith only [mul_le_mul_of_nonneg_right C D.nonneg])

#print axioms pass
end
end MIPStar.Connes.Phase3Small.Bud
