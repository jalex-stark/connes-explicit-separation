import Connes.Phase3Wing.HeddleReceipt

/-! Charge a moved row by two sign witnesses and the original rejected
box rectangle. The full cost of the copied row is absent here. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Weft Phase3Weft
open Win (sign)
noncomputable section
variable {n m l t d k : ℕ} {s : Layout n l t} {c : Board n m}
  {T : Rect d k} {ε θ : ℝ} {u : Weft.Trial (s.board c) T ε}
set_option maxHeartbeats 1600000

theorem turn {P R : Obs d} {Q : Obs k} {i j : J}
    (u : Square.Close θ (part P i true*T) (T*part Q i true))
    (v : Square.Close θ (part R j true*T) (T*part Q j true)) :
    size (comm P R i j T)^2 ≤ 4*θ^2 := by
  let X := part P i true*T - T*part Q i true
  let Y := part R j true*T - T*part Q j true
  have eq : comm P R i j T =
      (part R j true*X - X*part Q j true) - (part P i true*Y - Y*part Q i true) := by
    simp only [Phase3Weft.comm,Phase3Weft.delta,X,Y,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    rw [part_comm Q i j true true]
    abel
  rw [eq]
  apply le_trans (triangle _ _)
  have x := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) ((Phase3Gap.Tight.move R Q j true X).trans u) 2
  have y := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) ((Phase3Gap.Tight.move P Q i true Y).trans v) 2
  linarith only [x,y]

namespace Receipt
variable (p : Receipt s c u θ)
include p

theorem transfer (x : Fin n) {y : Fin m} {a b : I} (r : c.row x = none)
    (e : c.check x y a b = false) {f : Face l} (h : f.Match c x (s.origin f.index))
    (q : c.color y = f.axis) :
    size (readBit u.P f a*T*(u.Q (Fin.castAdd t y)).P b)^2 ≤ 2*(23*θ/32)^2 := by
  have w := sampled_of_bad h.1 (pin_bad r e h q (v:=a) rfl)
  have v := p.box f.index y h.1 w f.axis (sign a f.axis) b (fun _ z => pin_bad r e h q z)
  exact (pow_le_pow_left₀ (rectHSNorm_nonneg _ _) v 2).trans (by linarith only [sq_nonneg θ])

theorem face_cost
    {x : Fin n} {y : Fin m} (r : c.row x = none)
    {f z : Face l} (h : f.Match c x (s.origin f.index)) (q : c.color y = f.axis)
    (e : f.axis ≠ z.axis)
    (w : size (comm (u.P f.index) (u.P z.index) f.axis z.axis T)^2 ≤ 4*θ^2) :
    loss u.P f z T (u.Q (Fin.castAdd t y)) (c.check x y) ≤ (5*θ)^2 := by
  let Q := u.Q (Fin.castAdd t y)
  let X := comm (u.P f.index) (u.P z.index) f.axis z.axis T
  have a (b : I) :
      6*(∑ a : I, if c.check x y a b then 0 else blend (readBit u.P f a) (readBit u.P z a) T (Q.P b))
        ≤ 30*(23*θ/32)^2 + 8*size (X * Q.P b)^2 := by
    refine column (P:=u.P f.index) (T:=T) (ε:=23*θ) e (Q.P b)
      (fun a => c.check x y a b) ?_ ?_ (u.P z.index)
    · intro a a' ha ha'
      rw [← q]
      exact reject_sign r b a a' ha ha'
    · exact fun a ha => transfer p x r ha h q
  have z' := sum_le_sum (s:=univ) fun b _ => a b
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,← Finset.mul_sum,← Energy.cols Q X] at z'
  change size X^2 ≤ _ at w
  unfold loss
  rw [sum_comm]
  unfold Q at z'
  linarith only [z',w,sq_nonneg θ]

theorem row_cost (g : s.Valid c)
    (i : Fin t) (y : Fin m) :
    let r := s.moved i
    loss u.P r.first r.last T (u.Q (Fin.castAdd t y)) (c.check r.old y) ≤ (5*θ)^2 := by
  dsimp only
  obtain ⟨r,e,f,z,touched⟩ := g.rows i
  by_cases bad : ∃ a b, c.check (s.moved i).old y a b = false
  · obtain ⟨a,b,w⟩ := bad
    have h : size (comm (u.P (s.moved i).first.index) (u.P (s.moved i).last.index)
        (s.moved i).first.axis (s.moved i).last.axis T)^2 ≤ 4*θ^2 := by
      refine turn (Q:=u.Q (Fin.natAdd m i)) ?_ ?_
      · apply p.mirror _ i f.1 (by simp [Layout.uses])
        intro a b h
        simpa [Face.test] using (Bool.and_eq_true _ _).mp h |>.1
      · apply p.mirror _ i z.1 (by simp [Layout.uses])
        intro a b h
        simpa [Face.test] using (Bool.and_eq_true _ _).mp h |>.2
    rcases touched _ _ (active r w) with q|q
    · exact face_cost p r f q e h
    · rw [loss_comm]
      apply face_cost p r z q e.symm
      rw [← size_neg]
      simpa only [Phase3Weft.comm,Phase3Weft.delta,neg_sub] using h
  · push Not at bad
    have yes (a b : I) : c.check (s.moved i).old y a b = true := by
      cases w : c.check (s.moved i).old y a b <;> simp_all
    simp only [loss,yes,if_true,sum_const_zero]
    exact sq_nonneg _

#print axioms row_cost
end Receipt
end
end MIPStar.Connes.Phase3Wing.Heddle
