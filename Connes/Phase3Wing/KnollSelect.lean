import Connes.Phase3Wing.KnollWeight

namespace MIPStar.Connes.Phase3Wing.Knoll
open Square Matrix Weft Phase3Small
open Harbor (hit Rates alice bob)
open Loft (Seed charge)
variable {d k n m l t : ℕ} {w : Mask} (τ : Bool) (r : w.p.Centers) (s : Relay l (m+t))
   (u : Layout n l t) (c : Board n m) (Z : Fin t → Seed m t) (L : ℕ)

def Allow (i : Fin t) (f : Face l) (y : Fin m) : Prop :=
  s.p.pass f.index (Fin.castAdd t y) = s.p.x f.index ∧
  s.covers w (u.board c) f.index (Fin.castAdd t y) ∧
  240 * 200^2 * hit (w:=w) τ r s f y ^ 2 + 22 * charge (w:=w) τ r s u i (Z i) ≤ 20*(2000*L)^2

instance (i : Fin t) (f : Face l) (y : Fin m) :
    Decidable (Allow (w:=w) τ r s u c Z L i f y) := by unfold Allow; infer_instance

def Selected (i : Fin t) (f : Face l) : Prop :=
  (c.choices (u.origin f.index)).all (fun y =>
    decide (c.color y = f.axis → Allow (w:=w) τ r s u c Z L i f y)) = true

instance (i : Fin t) (f : Face l) : Decidable (Selected (w:=w) τ r s u c Z L i f) := by
  unfold Selected
  infer_instance

noncomputable section
variable {τ r s u c Z L}
theorem relax {i : Fin t} {f : Face l} (v : Selected (w:=w) τ r s u c Z L i f) :
    Loft.Selected (w:=w) τ r s u c Z (2*L) i f := by
  apply List.all_eq_true.mpr
  intro y hy
  apply decide_eq_true
  intro q
  have a : Allow (w:=w) τ r s u c Z L i f y := (of_decide_eq_true (List.all_eq_true.mp v y hy)) q
  refine ⟨a.1,a.2.1,?_⟩
  have v := a.2.2
  rw [show 2000*(2*L) = 2*(2000*L) by ring,mul_pow]
  omega

variable {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)

open Phase3Weft
theorem face_axis {x : Fin n} (y : Fin m) (o : c.row x = none) {f z : Face l}
    (p : f.Match c x (u.origin f.index)) (q : c.color y = f.axis)
    {i : Fin t} (v : Selected (w:=w) τ r s u c Z L i f)
    {a b : I} (bad : c.check x y a b = false) (e : f.axis ≠ z.axis)
    (w' : size (comm (alice D f.index) (alice D z.index) f.axis z.axis T)^2 ≤ (charge (w:=w) τ r s u i (Z i) : ℝ)/2000^2*δ^2) :
    loss (alice D) f z T (bob D (Fin.castAdd t y)) (c.check x y) ≤ ((L:ℝ)*δ)^2 := by
  have known := sampled_of_bad p.1 (pin_bad o bad p q (v:=a) rfl)
  have t : Allow (w:=w) τ r s u c Z L i f y := (of_decide_eq_true (List.all_eq_true.mp v y known)) q
  have k : 240 * 200^2 * (hit (w:=w) τ r s f y : ℝ)^2 +
      22 * (charge (w:=w) τ r s u i (Z i) : ℝ) ≤ 20*(2000*(L : ℝ))^2 := by exact_mod_cast t.2.2
  let K := (charge (w:=w) τ r s u i (Z i) : ℝ)/2000^2*δ^2
  have eq : (Real.sqrt K)^2 = K := Real.sq_sqrt (by unfold K; positivity)
  refine side (K:=Real.sqrt K) _ e ?_ (Loft.bundle_axis D o p q (relax v)) ?_ (by rw [eq]; exact w')
  · intro b a a' h₁ h₂
    rw [← q]
    exact Phase3Weft.reject_sign o _ _ _ h₁ h₂
  · rw [eq]
    unfold K
    linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg δ)]

#print axioms face_axis
end
end MIPStar.Connes.Phase3Wing.Knoll
