import Connes.Phase3Small.DoryExposed

/-! Lift two comparisons on an active branch by first subtracting the
gate-transformed versions. The remaining terms can be separated by
side. -/
namespace MIPStar.Connes.Phase3Small.Dory
open Square Matrix Weft Crew Oar
open Moor (lo hi)
open Braid.Frame (table)
open Win (sign side)
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 16384
variable {d k : ℕ} {T X Y Z F : Rect d k} {ε a b : ℝ}
  (s : Attempt (page first) T ε) (safe : Safe s)

theorem sub (u : Square.Close a X Y) (v : Square.Close b Z F) :
    Square.Close (a+b) (X-Z) (Y-F) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact u.add v.neg

include safe in
theorem pair16 :
    Square.Close (34*ε) (T*(s.B 16).val - T*(s.B 10).val*(s.B 16).val)
      (T*(s.B 10).val*(s.B 2).val - T*(s.B 2).val) := by
  have u := complete s safe (x:=7) (y:=16) (c:=1) (by decide) (by decide)
  have v := complete s safe (x:=7) (y:=2) (c:=2) (by decide) (by decide)
  have r : Square.Close (8*ε+8*ε)
      (part (s.P 7) 0 true*(T*(s.B 16).val)) (part (s.P 7) 0 true*(-(T*(s.B 2).val))) := by
    rw [Matrix.mul_neg]
    refine u.symm.trans ?_
    rw [show axis first 7 = 0 from rfl,opposite s 0 1 7 (by decide)]
    exact v.neg
  have h := twice r
  rw [Matrix.mul_neg,neg_sub_neg,← Matrix.mul_assoc,← Matrix.mul_assoc] at h
  have g : Square.Close ε (((s.P 7).row 0).val*T) (T*(s.B 10).val) := Tiller.same7 s
  have f := sub (Square.Close.refl (T*(s.B 16).val)) (g.right (s.B 16)).symm
  have l := sub (g.right (s.B 2)) (Square.Close.refl (T*(s.B 2).val))
  exact ((f.trans h).trans l).mono (by linarith)

abbrev P := part (s.P 34) 1 true
abbrev B := ((s.P 34).row 0)
abbrev F34 := ((s.P 34).row 2)

include safe in
theorem upper :
    Square.Close (10*ε) (P s*((F34 s).val*hi s)) (P s*(hi s*(s.B 25).val)) := by
  have z := s.side_test 25 (p:=side ((page first).col 25) 2) (i:=1) (j:=3) (by decide)
  rw [Obs.split_pair _ (by decide),Matrix.add_mul] at z
  have u := (z.left (F34 s)).lproj (part_proj (s.P 34) 1 true)
  have v := (z.right (s.B 25)).lproj (part_proj (s.P 34) 1 true)
  have w := tested (T:=T) 1 2 (s.P 34) (s.Q 25)
    (Attempt.sideBit (page first) 25 (side ((page first).col 25) 2)) s.pos (by
      intro a b e t q
      have bad : ∀ a b, Attempt.sideBit (page first) 25 (side ((page first).col 25) 2) b = true →
          sign a 2 ≠ sign b 1 → table.check 34 25 a b = false := by decide
      exact safe 34 25 (by decide) a b (bad _ _ t q) (.inr e))
  exact ((u.trans w).trans v.symm).mono (by linarith)

theorem invert (X : Rect d k) :
    P s*((B s).val*((Tiller.gate34 s).val*X)) = -(P s*((B s).val*X)) := by
  have q : P s * (B s).val * (Tiller.gate34 s).val = -(P s * (B s).val) := by
    change (s.P 34).eval (fun a => bit (sign a 1 == true)) *
      (s.P 34).eval (fun a => pm (sign a 0)) *
      (s.P 34).eval (fun a => pm (sign a 1)) = - ((s.P 34).eval (fun a => bit (sign a 1 == true)) *
        (s.P 34).eval (fun a => pm (sign a 0)))
    apply (s.P 34).ext
    intro a
    simp only [Matrix.mul_assoc,Matrix.neg_mul,Obs.at_right,Matrix.mul_smul]
    cases sign a 1 <;> cases sign a 0 <;> simp [pm,bit]
  simp only [← Matrix.mul_assoc,q,Matrix.neg_mul]

include safe in
theorem branch :
    Square.Close (74*ε) (P s*(T*(s.B 4).val))
      (P s*(hi s*(s.B 25).val*(s.B 15).val-hi s*(s.B 25).val)) := by
  have u := complete s safe (x:=34) (y:=4) (c:=0) (by decide) (by decide)
  have v : Square.Close (10*ε) (P s*((B s).val*hi s)) (-(P s*(hi s*(s.B 25).val))) := by
    rw [P,B,opposite s 1 0 34 (by decide)]
    exact (upper s safe).neg
  have m := Square.Close.left (Tiller.up s) (B s)
  have r := m.lproj (part_proj (s.P 34) 1 true)
  rw [L,R,invert,← Matrix.mul_assoc _ (hi s),← Matrix.mul_assoc _ ((B s).val * hi s)] at r
  have k := r.trans (v.right (s.B 15))
  rw [Matrix.neg_mul,Matrix.mul_assoc _ (hi s * _)] at k
  have z := k.neg
  rw [neg_neg,neg_neg] at z
  have w := z.add v
  rw [← Matrix.mul_add,← Matrix.mul_add (B s).val,
      show lo s + hi s = T from all_corners s (by decide : Faces 0 2 1 3),
      ← sub_eq_add_neg,← Matrix.mul_sub] at w
  exact (u.symm.trans w).mono (by linarith)

#print axioms pair16
#print axioms branch
end
end MIPStar.Connes.Phase3Small.Dory
