import Connes.Phase3Weft.Column

/-! For a moved row the matching face is determined by the question,
and the rejected sign by the right answer. Charge both orders together. -/
namespace MIPStar.Connes.Phase3Weft
open Square Matrix AltPort Finset Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε : ℝ}
set_option maxHeartbeats 1300000

theorem reject_sign {x : Fin n} {y : Fin m} (r : c.row x = none) (b a a' : I)
    (e : c.check x y a b = false) (e' : c.check x y a' b = false) :
    sign a (c.color y) = sign a' (c.color y) := by
  simp only [Board.check,r] at e e'
  cases h : c.slot x (c.color y) (Win.side (c.col y) b) with
  | none => simp [h] at e
  | some o =>
    obtain ⟨z,f⟩ := o
    simp only [h] at e e'
    cases f <;> cases p : sign a (c.color y) <;> cases q : sign a' (c.color y) <;>
      cases w : sign b 1 <;> simp_all

theorem transfer_sq (u : Weft.Trial (s.board c) T ε)
    (x : Fin n) {y : Fin m} {a b : I} (r : c.row x = none) (e : c.check x y a b = false)
    {f : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis) :
    size (readBit u.P f a*T*(u.Q (Fin.castAdd t y)).P b)^2 ≤ 2*(ε/32)^2 := by
  have w := sampled_of_bad h.1 (pin_bad r e h q (v := a) rfl)
  apply part_bound
  intro i p
  refine u.test _ _ (s.known c _ y w) i b ?_
  rw [s.compare c _ y w]
  exact pin_bad r e h q p

def loss (P : Fin l → Obs d) (f z : Face l) (T : Rect d k) (Q : Obs k) (V : I → I → Bool) :=
  ∑ a : I, ∑ b : I, if V a b then 0 else blend (readBit P f a) (readBit P z a) T (Q.P b)

theorem loss_comm (P : Fin l → Obs d) (f z : Face l) (T : Rect d k)
    (Q : Obs k) (V : I → I → Bool) :
    loss P f z T Q V = loss P z f T Q V := by
  unfold loss
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [blend_comm]

theorem face_cost (u : Weft.Trial (s.board c) T ε)
    {x : Fin n} {y : Fin m} (r : c.row x = none)
    {f z : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis)
    (e : f.axis ≠ z.axis)
    (w : size (comm (u.P f.index) (u.P z.index) f.axis z.axis T)^2 ≤ 32*(ε/32)^2) :
    loss u.P f z T (u.Q (Fin.castAdd t y)) (c.check x y) ≤ (ε/4)^2 := by
  let Q := u.Q (Fin.castAdd t y)
  let X := comm (u.P f.index) (u.P z.index) f.axis z.axis T
  have a (b : I) :
      6*(∑ a : I, if c.check x y a b then 0 else blend (readBit u.P f a) (readBit u.P z a) T (Q.P b))
        ≤ 30*(ε/32)^2 + 8*size (X * Q.P b)^2 := by
    refine column (P:=u.P f.index) (T:=T) (ε:=ε) e (Q.P b)
      (fun a => c.check x y a b) ?_ ?_ (u.P z.index)
    · intro a a' ha ha'
      rw [← q]
      exact reject_sign r b a a' ha ha'
    · exact fun a ha => transfer_sq u x r ha h q
  have z' := sum_le_sum (s:=univ) fun b _ => a b
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← Energy.cols Q X] at z'
  change size X^2 ≤ _ at w
  unfold loss
  rw [sum_comm]
  unfold Q at z'
  linarith only [z',w,sq_nonneg ε]

theorem row_cost (g : s.Valid c) (u : Weft.Trial (s.board c) T ε)
    (i : Fin t) (y : Fin m) :
    let r := s.moved i
    loss u.P r.first r.last T (u.Q (Fin.castAdd t y)) (c.check r.old y) ≤ (ε/4)^2 := by
  dsimp only
  obtain ⟨r,e,f,z,touched⟩ := g.rows i
  by_cases bad : ∃ a b, c.check (s.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have h : size (comm (u.P (s.moved i).first.index) (u.P (s.moved i).last.index)
        (s.moved i).first.axis (s.moved i).last.axis T)^2 ≤ 32*(ε/32)^2 := by
      refine turn_sq (Q:=u.Q (Fin.natAdd m i)) ?_ ?_ true true
      · intro a b p
        refine u.test _ _ (s.used c _ i (by simp [Layout.uses])) a b ?_
        rw [s.sent]
        simp [MyRow.test,Face.test,p]
      · intro a b p
        refine u.test _ _ (s.used c _ i (by simp [Layout.uses])) a b ?_
        rw [s.sent]
        simp [MyRow.test,Face.test,p]
    rcases touched _ _ (active r w) with q|q
    · exact face_cost u r f q e h
    · rw [loss_comm]
      apply face_cost u r z q e.symm
      rw [← size_neg]
      simpa only [comm,delta,neg_sub] using h
  · push Not at bad
    have yes (a b : I) : c.check (s.moved i).old y a b = true := by
      cases w : c.check (s.moved i).old y a b <;> simp_all
    simp only [loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

#print axioms face_cost
#print axioms row_cost
end
end MIPStar.Connes.Phase3Weft
