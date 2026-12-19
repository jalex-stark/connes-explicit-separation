import Connes.Phase3Small.Staging

/-! Weighted corner transport. The noninitial rows need only the
column cost and half the first-row cost for phase alignment. -/
namespace MIPStar.Connes.Phase3Small.Gauge
open Square Matrix AltPort
open Win (sign colsign gray)
open Wide (lo hi jump backjump ne locate band holds band_sum phase sign_rule)
open Nine (round_left round_right times factor modulus)
open Shift (start seed stay middle)
open Flow (base cut target factor_small diag)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε A B C : ℝ} {g : Snap T ε} (zG : Gauge g A B C)
include zG
theorem restrict {u v : U d} {η : ℝ} (h : AtVec T η u v) (i : I) :
    AtVec (g.atC i) (η+rowCost zG.ρ/2) u v := by
  apply close_four
  rw [Snap.atC,L,L,← Matrix.mul_smul,Obs.expand_apply,← Matrix.mul_smul,Obs.expand_apply,
    Matrix.mul_add,Matrix.mul_add,Matrix.mul_sum,Matrix.mul_sum]
  simp only [Matrix.mul_smul]
  have q (m : J) : Square.Close (η+2*zG.ρ 0 m)
      (pm (ch i m) • L u (L (g.u 0 m) T))
      (pm (ch i m) • L v (L (g.u 0 m) T)) := by
    rw [← Square.L_mul,← Square.L_mul]
    exact Square.Close.pm (h.right (zG.mate 0 m)) _
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  exact (Square.Close.add h (((q 0).add (q 1)).add (q 2))).mono (by
    rw [rowCost,Fin.sum_univ_three]; linarith)

theorem last (j : J) :
    AtVec T (colCost zG.ρ j) (g.u 2 j) (twist (decide (j=2)) (g.u 1 j * g.u 0 j)) := by
  have m := (zG.mate 1 j).comp (zG.mate 0 j)
  unfold Snap.v at m
  rw [← Obs.col_comm,Obs.col_mul] at m
  by_cases e : j = 2
  · rw [if_pos e] at m
    have h := Square.Close.neg m
    rw [R_neg,neg_neg,← L_neg] at h
    have w : Step (zG.ρ 1 j+zG.ρ 0 j) T T (-(g.u 1 j*g.u 0 j)) (g.v 2 j) := h
    rw [decide_eq_true e]
    exact ((zG.mate 2 j).same w).mono (by rw [colCost,Fin.sum_univ_three]; linarith)
  · rw [if_neg e] at m
    rw [decide_eq_false e]
    exact ((zG.mate 2 j).same m).mono (by rw [colCost,Fin.sum_univ_three]; linarith)

theorem cell (x : J) (hx : x ≠ 0) (j : J) (i : I) :
    Square.Close (C) (L (g.F (move j)) (g.atC i))
      (pm (phase x j i) • L (g.u x j) (g.atC i)) := by
  rw [Snap.F,Obs.shift_move]
  rcases ((by decide : ∀ x : J, x≠0 → x=1 ∨ x=2) x hx) with rfl | rfl
  · rw [show pm (phase 1 j i) = 1 from rfl,one_smul]
    exact (Square.Close.refl _).mono (by linarith only [zG.c])
  have h := restrict zG (last zG j) i
  rw [AtVec,L_twist,Square.L_mul,Flow.diag,L,L,Matrix.mul_smul,smul_smul,← pm_xor] at h
  have t := h.symm.pm (decide (j=2) ^^ ch i j)
  rw [smul_smul,pm_sq,one_smul] at t
  exact t.mono (zG.fix j)

theorem fixes (x : J) (hx : x ≠ 0) (a : I) (j : J) (i : I) :
    Square.Close (C) (target g x a * L (g.F (move j)) (g.atC i))
      (pm (phase x j i ^^ sign a j) • (target g x a * g.atC i)) := by
  have w : (g.p x).P a * (g.u x j).val = pm (sign a j) • (g.p x).P a :=
    (g.p x).at_left _ _
  have t := (cell zG x hx j i).lproj ((g.p x).proj a)
  rw [Matrix.mul_smul,L,L,← Matrix.mul_assoc _ (g.u x j).val,w,Matrix.smul_mul,
    smul_smul,← pm_xor] at t
  exact t

theorem fixes_any (x : J) (hx : x ≠ 0) (a : I) (i : I) :
    ∃ f : Bool, Square.Close (C) (target g x a * L (g.F i) (g.atC i))
      (pm f • (target g x a * g.atC i)) := by
  rcases (by decide : ∀ i, i=0 ∨ ∃ j : J, i=move j) i with rfl|⟨j,rfl⟩
  · refine ⟨false,?_⟩
    rw [g.F_zero,L_one,show pm false = 1 from rfl,one_smul]
    exact (Square.Close.refl _).mono (by linarith only [zG.c])
  exact ⟨_,fixes zG x hx a j _⟩

theorem connects (j : J) (b : I) :
    Square.Close (A) (L (g.F (move j)) (base g j b * Shift.cell g j b))
      (pm (sign b 1) • (g.atC (hi j b) * Shift.cell g j b)) := by
  have w := Square.Close.rproj (zG.shift_step (move j) (lo j b)) ((g.q j).proj b)
  have s : ((g.q j).row 1).val * (g.q j).P b = pm (sign b 1) • (g.q j).P b :=
    (g.q j).at_right _ _
  rw [jump,L,R,middle,Matrix.mul_assoc,Matrix.mul_assoc,s,Matrix.mul_smul] at w
  exact w

theorem near_row (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    Square.Close (A) (target g x a * (base g j b * Shift.cell g j b))
      (target g x a * (g.atC (hi j b) * Shift.cell g j b)) := by
  have r := (Square.Close.rproj (zG.relay x hx j (lo j b)) ((g.q j).proj b)).lproj ((g.p x).proj a)
  have w : (g.p x).P a * (g.u x j).val = pm (sign a j) • (g.p x).P a :=
    (g.p x).at_left _ _
  have v : (g.v x j).val * (g.q j).P b = pm (colsign b j x) • (g.q j).P b :=
    (g.q j).at_right _ _
  rw [jump,L,R,← Matrix.mul_assoc,← Matrix.mul_assoc,w,h,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_assoc (g.atC (hi j b)),v,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_assoc] at r
  have t := r.pm (colsign b j x)
  simp only [smul_smul,pm_sq,one_smul] at t
  exact t

theorem double (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    Square.Close (A+B) ((2:ℂ) • (target g x a * base g j b * Shift.cell g j b))
      (target g x a * T * Shift.cell g j b) := by
  have p := ((pair_band zG j b).rproj ((g.q j).proj b)).lproj ((g.p x).proj a)
  rw [Matrix.mul_assoc T,holds,Matrix.add_mul,Matrix.mul_add] at p
  have w := (Square.Close.refl (target g x a * (base g j b * Shift.cell g j b))).add
    (near_row zG x hx j a b h)
  rw [two_smul,Matrix.mul_assoc,Matrix.mul_assoc (target g x a) T]
  exact (w.trans p).mono (by linarith)

structure Moves (zG : Gauge g A B C) where
  left : J → I → U d
  right : J → I → U k
  initial : ∀ a, left 0 a = g.F (gray a)
  alice : ∀ x, x ≠ 0 → ∀ a, Square.Close (3*A) ((left x a).val * start g)
    ((2:ℂ) • (target g x a * start g))
  bob : ∀ j b, Square.Close (2*A+(6+283/200)*B) (start g * (right j b).val)
    (factor • L (g.F (lo j b)) (base g j b * Shift.cell g j b))

theorem available : Nonempty (Moves zG) := by
  have w (x : J) (a : I) : ∃ u : U d, (x=0 → u = g.F (gray a)) ∧
      (x ≠ 0 → Square.Close (3*A) (u.val * start g) ((2:ℂ) • (target g x a * start g))) := by
    by_cases h : x=0
    · exact ⟨_,fun _ => rfl,fun q => False.elim (q h)⟩
    obtain ⟨u,t⟩ := to_alice zG x h a
    exact ⟨u,fun q => False.elim (h q),fun _ => t⟩
  choose u hu using w
  choose v hv using to_bob zG
  exact ⟨⟨u,v,fun a => (hu 0 a).1 rfl,fun x h a => (hu x a).2 h,hv⟩⟩

theorem first (j : J) (a b : I) (h : sign a j = colsign b j 0) :
    ∃ f : Bool, Square.Close (A)
      (L (g.F (gray a)) (L (g.F (lo j b)) (base g j b * Shift.cell g j b)))
      (pm f • ((g.p 0).P a * T * Shift.cell g j b)) := by
  rw [← Square.L_mul,g.F_mul,show (g.p 0).P a = (g.p 0).E (gray a) by
    rw [Obs.E,gray_gray]]
  rcases locate a j b h with e|e
  · refine ⟨false,?_⟩
    rw [e,plus_self,g.F_zero,L_one,show pm false = 1 from rfl,one_smul]
    exact (Square.Close.refl _).mono (by linarith only [zG.a])
  refine ⟨sign b 1,?_⟩
  rw [e,plus_flip,show plus (lo j b) (hi j b) = move j from plus_ends j (Win.side (some j) b)]
  exact connects zG j b

theorem shifted (x : J) (hx : x ≠ 0) (j : J) (a b : I)
    (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (A+B+2*C)
      ((2:ℂ) • (target g x a * L (g.F (lo j b)) (base g j b * Shift.cell g j b)))
      (pm f • (target g x a * T * Shift.cell g j b)) := by
  obtain ⟨f,t⟩ := fixes_any zG x hx a (lo j b)
  have r := times (t.rproj ((g.q j).proj b)) 2
  rw [Complex.norm_ofNat,L,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.smul_mul,
    smul_comm (2:ℂ) (pm f)] at r
  refine ⟨f,?_⟩
  exact (r.trans ((double zG x hx j a b h).pm _)).mono (by linarith)

omit zG in
def cost (A B C : ℝ) := 3*A + 2*(2*A+(6+283/200)*B) + (283/200)*(A+B+2*C)

namespace Moves
variable {zG} (t : Moves zG)
theorem route (x j : J) (a b : I) (h : sign a j = colsign b j x) :
    ∃ f : Bool, Square.Close (cost A B C) ((t.left x a).val * start g * (t.right j b).val)
      (factor • (pm f • ((g.p x).P a * T * (g.q j).P b))) := by
  by_cases hx : x=0
  · subst x
    obtain ⟨f,w⟩ := first zG j a b h
    have p := (t.bob j b).left (g.F (gray a))
    rw [Matrix.mul_smul] at p
    refine ⟨f,?_⟩
    rw [t.initial,Matrix.mul_assoc (g.F _).val]
    exact (p.trans (times w factor)).mono (by
      unfold cost
      linarith only [zG.a,zG.b,zG.c,mul_le_mul_of_nonneg_right factor_small zG.a])
  obtain ⟨f,w⟩ := shifted zG x hx j a b h
  have p := (t.alice x hx a).right (t.right j b)
  rw [Matrix.smul_mul,Matrix.mul_assoc (target g x a)] at p
  have q := times ((t.bob j b).lproj ((g.p x).proj a)) 2
  rw [Matrix.mul_smul,smul_comm (2:ℂ) factor,Complex.norm_ofNat] at q
  refine ⟨f,?_⟩
  exact ((p.trans q).trans (times w factor)).mono (by
    unfold cost
    have z : 0 ≤ A+B+2*C := by linarith only [zG.a,zG.b,zG.c]
    linarith only [mul_le_mul_of_nonneg_right factor_small z])

#print axioms route
end Moves

end
end MIPStar.Connes.Phase3Small.Gauge
