import Connes.Phase3Small.MoorExposed

/-! A projection onto the high sector recovers the full D25 mirror
from two comparisons made only on the active side of the D8 gate. -/
namespace MIPStar.Connes.Phase3Small.Moor
open Square Matrix Weft
open OarA
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt (Crew.page Oar.first) T ε)

theorem branch_eigen (X : Rect d k) :
    P s*((F s).val*((A s).val*X)) = -(P s*((F s).val*X)) := by
  have q : P s * (F s).val * (A s).val = -(P s * (F s).val) := by
    change (s.P 33).eval (fun a => bit (Win.sign a 0 == true)) *
      (s.P 33).eval (fun a => pm (Win.sign a 2)) *
      (s.P 33).eval (fun a => pm (Win.sign a 0)) = - ((s.P 33).eval (fun a => bit (Win.sign a 0 == true)) *
        (s.P 33).eval (fun a => pm (Win.sign a 2)))
    apply (s.P 33).ext
    intro a
    simp only [Matrix.mul_assoc,Matrix.neg_mul,Obs.at_right,Matrix.mul_smul]
    cases Win.sign a 0 <;> cases Win.sign a 2 <;> simp [pm,bit]
  simp only [← Matrix.mul_assoc,q,Matrix.neg_mul]

theorem combine (safe : Crew.Safe s) :
    Square.Close (89*ε) (P s*(hi s*(s.B 25).val))
      (-(P s*((lo s*(s.B 26).val)*(s.B 8).val))) := by
  have g := ((hi_move s).left (F s)).lproj (part_proj (s.P 33) 0 true)
  rw [branch_eigen s] at g
  have l := (lower s safe).right (s.B 8)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc (P s)] at l
  have w := ((exposed s safe).symm.neg.trans g).trans l
  simpa only [neg_neg] using w.neg.mono (show 10*ε+69*ε+10*ε ≤ 89*ε by linarith)

theorem project (X : Rect d k) :
    H s * (P s*X) + H s * (P s*X) = H s * X - H s * ((A s).val*X) := by
  rw [A,Twig.row_two,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,two_smul,
    Matrix.mul_sub,Matrix.mul_add]
  change _ = H s * X - (H s * X - (H s * (P s * X) + H s * (P s * X)))
  abel

theorem recover (safe : Crew.Safe s) :
    Square.Close (316*ε) (hi s*(s.B 25).val) (hi s*(mirror s).val) := by
  have hp : IsStarProjection (H s) := (s.frame.p 0).pick_proj _
  have f := (combine s safe).lproj hp
  rw [Matrix.mul_neg] at f
  have both := f.add f
  rw [← neg_add,project,project,← Matrix.mul_assoc (H s) (hi s),HH,
    ← Matrix.mul_assoc (H s) (lo s * _),← Matrix.mul_assoc (H s) (lo s),HL,
    Matrix.zero_mul,Matrix.zero_mul,zero_sub,neg_neg] at both
  have e := (hi_move s).lproj hp
  rw [← Matrix.mul_assoc (H s) (lo s),HL,Matrix.zero_mul] at e
  have u := ((Square.Close.refl (hi s*(s.B 25).val)).add (e.right (s.B 25)).neg)
  rw [Matrix.zero_mul,neg_zero,add_zero,← sub_eq_add_neg] at u
  have g := (lo_move s).lproj hp
  rw [← Matrix.mul_assoc (H s) (hi s),HH] at g
  have r := (g.right (s.B 26)).right (s.B 8)
  simp only [Matrix.mul_assoc] at both u r
  change Square.Close _ _ (hi s*((s.B 8).val*(s.B 26).val*(s.B 8).val))
  rw [Matrix.mul_assoc (s.B 8).val]
  exact ((u.symm.trans both).trans r).mono (by linarith)

#print axioms combine
#print axioms recover
end
end MIPStar.Connes.Phase3Small.Moor
