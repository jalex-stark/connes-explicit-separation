import Deprecated.Connes.Phase3Small.CrewClip
import Deprecated.Connes.Phase3Small.CanopyRead

namespace MIPStar.Connes.Phase3Small.Crew
open Square Weft Phase3Weft AltPort
open Harbor (Rates alice bob hitCost)
open Canopy (Design seen box)
open Braid.Frame (table)
open Win (sign)
variable (G : Gates) {l t h k : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers)
  (s : Relay l (31+t)) (u : Layout 51 l t)
  (d : Design l 31 t) (L : ℕ)

def Local (x : Fin 51) (y : Fin 31) : Prop :=
  ∃ i : Fin l, u.restore x = .inl i ∧ d.spare i = none ∧ d.inverted y = false ∧
    d.special y = none ∧ w.usable (s.p.x i) (s.p.y (Fin.castAdd t y)) ∧
    hitCost (w:=w) τ r (s.p.x i) (s.p.y (Fin.castAdd t y)) ≤ 10*L ∧
    ∀ a b, table.check x y a b = false → sign a (axis G x) = true →
      s.board (u.board table) (s.p.x i) (s.p.y (Fin.castAdd t y)) a b = false

instance (x : Fin 51) (y : Fin 31) : Decidable (Local G (w:=w) τ r s u d L x y) := by
  unfold Local; infer_instance

def Fine := ∀ x, ∀ y ∈ table.choices x, spare G x y = true → Local G (w:=w) τ r s u d L x y

instance : Decidable (Fine G (w:=w) τ r s u d L) := by unfold Fine; infer_instance

noncomputable section
variable {G} (F : Frame G) {T : Rect h k} {δ : ℝ} {τ r s u d L}
  (D : Rates (w:=w) τ r (s.board (u.board table)) T δ)

theorem direct {x : Fin 51} {y : Fin 31} {a b : I}
    (z : Local G (w:=w) τ r s u d L x y)
    (f : table.check x y a b = false) (v : sign a (axis G x) = true) :
    entry u (seen (reduced D F) d) (u.restore x) a T (box (reduced D F) d y b) ≤
      ((L:ℝ)*δ)^2 := by
  obtain ⟨i,e,i',p,q,t',m,g⟩ := z
  let U := s.p.x i
  let V := s.p.y (Fin.castAdd t y)
  have z := D.hit U V t' id id a b (by
    intro a' b' h w
    change a' = a at h
    change b' = b at w
    subst a' b'
    exact g a b f v)
  change size (((D.a U).obs id).P a*T*((D.b V).obs id).P b) ≤ _ at z
  rw [Tide.whole,Tide.whole] at z
  have m' : (hitCost (w:=w) τ r U V : ℝ) ≤ 10*L := by exact_mod_cast m
  have z' := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (z.trans
    (show (hitCost (w:=w) τ r U V : ℝ)/10*δ ≤ L*δ by
      linarith only [mul_le_mul_of_nonneg_right m' D.nonneg])) 2
  simp only [entry,e,operator,flipped,Sum.elim_inl,seen,i',box,p,Bool.false_eq_true,if_false,q]
  change (size ((Tide.plain (D.a U)).P a*T*(Tide.plain (D.b V)).P b)^2 +
    size ((Tide.plain (D.a U)).P a*T*(Tide.plain (D.b V)).P b)^2)/2 ≤ _
  linarith only [z']

end
end MIPStar.Connes.Phase3Small.Crew
