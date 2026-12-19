import Connes.Phase3Small.CrewRotate

/-! A row can be completed provided its gate is nearly flipped
by the selected control, and Bob's signal transforms accordingly. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Weft Matrix AltPort
open Braid.Frame (table)
open Win (sign)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} {G : Gates}
    (s : Attempt (page G) T ε) (x : Fin 51) (c : J) (n : ℕ)

def target (c : J) (y : Fin 31) (b : I) : I :=
  if table.color y = c then b else Birch.flip b

def Moves (m : ℕ) : Prop := ∀ y ∈ table.choices x, spare G x y = true →
    ∀ a b, table.check x y a b = false → ∃ V : U k,
      Square.Close (m*ε) ((control s c).val*(T*(s.Q y).P b))
        ((T*(s.Q y).P (target c y b))*V.val)

def Works : Prop :=
  G x = some (axis G x) ∧ axis G x ≠ c ∧
    ∃ a b : ℕ, a+2*b+2 ≤ 2*n ∧
      Anti (control s c) ((s.P x).row (axis G x)) T (a*ε) ∧ Moves s x c b

theorem non_magic (fr : Frame G) (q : G x = some (axis G x)) :
    table.row x = none := by
  have f : ∀ x, table.row x = none ∨ ∃ i, x = table.X i := by decide +kernel
  rcases f x with h|⟨i,e⟩
  · exact h
  subst x
  rw [fr i] at q
  contradiction

theorem same_check {y : Fin 31} {a b : I} (fr : Frame G) (q : G x = some (axis G x))
    (h : spare G x y = false) (z : table.check x y a b = false) :
    table.check x y (turn (axis G x) a) b = false := by
  have u : axis G x = table.color y := by simpa [spare,keep,q] using h
  rw [u]
  rw [Board.check,non_magic x fr q] at z ⊢
  simp only [same]
  exact z

theorem transform {y : Fin 31} {a b : I} (fr : Frame G) (q : G x = some (axis G x))
    (h : spare G x y = true) (z : table.check x y a b = false) :
    table.check x y (turn c a) (target c y b) = false := by
  have u : axis G x ≠ table.color y := by simpa [spare,keep,q] using h
  rw [Board.check,non_magic x fr q] at z ⊢
  have t : ∀ (g : J) (f : Bool) (a b : I) (c : J) (p : Option J),
      Win.side p (if g = c then b else Birch.flip b) = Win.side p b ∧
      ((sign (turn c a) g ^^ f) = sign (if g = c then b else Birch.flip b) 1 ↔
        (sign a g ^^ f) = sign b 1) := by decide +kernel
  simp only [target,(t (table.color y) false a b c (table.col y)).1]
  cases e : table.slot x (table.color y) (Win.side (table.col y) b) with
  | none => simp [e] at z
  | some z' =>
    obtain ⟨y',f⟩ := z'
    simpa [e,(t (table.color y) f a b c (table.col y)).2] using z

theorem fixed (fr : Frame G) (safe : Safe s) (w : Works s x c n) (mn : 2 ≤ n)
    (y : Fin 31) (t : y ∈ table.choices x) (a b : I) (z : table.check x y a b = false) :
    size (reread (axis G x) c (s.P x) (control s c) a*T*(s.Q y).P b) ≤ n*ε := by
  obtain ⟨q,f,i,j,m,g,r⟩ := w
  have hi : 2*ε ≤ n*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast mn) s.pos
  cases v : sign a (axis G x)
  · cases e : spare G x y
    · have u := safe _ _ t _ _ z (.inl e)
      have l := safe _ _ t _ _ (same_check x fr q e z) (.inl e)
      have bnd : Square.Close (2*ε) (part (s.P x) (axis G x) (sign a (axis G x))*T*(s.Q y).P b) 0 := by
        rw [Square.Close,sub_zero,part_two,Matrix.add_mul,Matrix.add_mul]
        exact (rectHSNorm_add_le _ _ _).trans (by linarith only [u,l])
      have p := (bnd.left (control s c)).lproj (part_proj (s.P x) c (sign a c))
      rw [Square.Close,Matrix.mul_zero,Matrix.mul_zero,sub_zero] at p
      rw [reread,if_neg (by rw [v]; decide)]
      simp only [Matrix.mul_assoc] at p ⊢
      exact p.trans hi
    · obtain ⟨V,u⟩ := r _ t e _ _ z
      have p := (inactive f _ _ a v g).rproj ((s.Q y).proj b)
      have d := u.lproj ((s.P x).proj (turn c a))
      rw [Matrix.mul_assoc ((s.P x).P (turn c a)),Matrix.mul_assoc (control s c).val T] at p
      rw [← Matrix.mul_assoc _ (T*(s.Q y).P (target c y b)),← Matrix.mul_assoc ((s.P x).P (turn c a)) T] at d
      have L := (p.trans d).bound
      have o := safe _ _ t _ _ (transform x c fr q e z) (.inr (by rw [opposite f,v]; rfl))
      have l : (i:ℝ)+2*j+2 ≤ 2*n := by exact_mod_cast m
      simp only [size,rectHSNorm_mul_unitary] at L o ⊢
      exact L.trans (by linarith only [o,mul_le_mul_of_nonneg_right l s.pos])
  · rw [active f _ _ _ v]
    exact (safe _ _ t _ _ z (.inr v)).trans (by linarith only [hi,s.pos])

#print axioms same_check
#print axioms transform
#print axioms fixed
end
end MIPStar.Connes.Phase3Small.Crew
