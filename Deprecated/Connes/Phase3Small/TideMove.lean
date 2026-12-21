import Deprecated.Connes.Phase3Small.TidePins

/-! Control all right answers rejected for one fixed left answer.
For moved questions the first sign is measured without disturbance,
while the other costs the sum of the two pin errors. -/
namespace MIPStar.Connes.Phase3Small.Tide
open Square Matrix Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {w : Mask} {r : w.p.Centers}
    {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
    {T : Rect d k} {δ : ℝ}
    (D : Coast.Rates (w:=w) r (s.board (u.board c)) T δ)
    (h : s.Valid w (u.board c)) (ready : Ready (w:=w) r s u c)
    (valid : u.Valid c) (paid : Coast.Paid (w:=w) r s (u.board c) 600000)
include h

theorem shift (x : Fin n) (y : Fin m) (a : I) (g : Bits)
    (bad : ∀ j, g j = true → c.check x y a j = false) {j : I} (e : g j = true)
    (o : c.row x = none) {f : Face l} (p : f.Match c x (u.origin f.index))
    (q : c.color y = f.axis) (v : reliable (w:=w) r s u c f.index = true) :
    size (readBit (left D) f a*T*(right D (Fin.castAdd t y)).pick g) ≤ 26000*δ := by
  have z := sampled_of_bad p.1 (pin_bad o (bad j e) p q (v:=a) rfl)
  have z' := u.known c _ y z
  obtain ⟨e',k⟩ := get _ _ _ _ v z'
  obtain ⟨d',a'⟩ := direct h _ _ z' e'
  unfold readBit left right
  rw [part_sign,pick]
  refine (D.hit _ _ d' _ _ _ _ ?_).trans ?_
  · intro i b hi hb
    apply Bool.eq_false_iff.mpr
    intro t'
    have b' := a' _ _ t'
    rw [u.compare _ _ y z] at b'
    exact Bool.false_ne_true ((pin_bad o (bad b hb) p q hi).symm.trans b')
  · have v' : (Coast.hitCost (w:=w) r (s.p.x f.index) (s.p.y (Fin.castAdd t y)) : ℝ) ≤ 260000 :=
      by exact_mod_cast k
    linarith only [mul_le_mul_of_nonneg_right v' D.nonneg]

include valid ready

theorem moved (i : Fin t) (y : Fin m) (a : I) (g : Bits)
    (bad : ∀ j, g j = true → c.check (u.moved i).old y a j = false) :
    size (step (u.moved i) (left D) a*T*(right D (Fin.castAdd t y)).pick g) ≤ 81000*δ := by
  by_cases ex : ∃ j, g j = true
  · obtain ⟨j,e⟩ := ex
    obtain ⟨o,_,p,z,touched⟩ := valid.rows i
    rcases touched _ _ (active o (bad j e)) with q|q
    · have a₁ := restrict_factor (shift D h _ _ _ _ bad e o p q (ready i).1)
        (read_proj (left D) (u.moved i).last a)
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at a₁
      exact a₁.trans (by linarith only [D.nonneg])
    · have a₁ := restrict_factor (shift D h _ _ _ _ bad e o z q (ready i).2.1)
        (read_proj (left D) (u.moved i).first a)
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at a₁
      have d' := ((turn D h ready i a).rproj ((right D (Fin.castAdd t y)).pick_proj g)).bound
      exact d'.trans (by linarith only [a₁])
  · have ef : ∀ j, g j = false := fun j => Bool.eq_false_iff.mpr (fun s => ex ⟨j,s⟩)
    simp only [Obs.pick,Obs.eval,ef,bit,Bool.false_eq_true,if_false,zero_smul,Finset.sum_const_zero,
      Matrix.mul_zero,size,AltPort.rectHSNorm_zero]
    exact mul_nonneg (by norm_num) D.nonneg

include paid
theorem applied (x : Fin l ⊕ Fin t) (y : Fin m) (a : I) (g : Bits)
    (v : y ∈ c.choices (u.source x)) (bad : ∀ j, g j = true → c.check (u.source x) y a j = false) :
    size (operator u (Coast.trial D h paid).P x a*T*
      ((Coast.trial D h paid).Q (Fin.castAdd t y)).pick g) ≤ 81000*δ := by
  change size (operator u (left D) x a*T*((D.b _).obs id).pick g) ≤ _
  rw [whole]
  cases x with
  | inl x =>
    refine (row D h paid x _ (u.known c _ y v) a g ?_).trans (by linarith only [D.nonneg])
    intro j hj
    exact (u.compare c _ _ v a j).trans (bad _ hj)
  | inr i => exact moved D h ready valid _ _ _ _ bad

#print axioms applied
end
end MIPStar.Connes.Phase3Small.Tide
