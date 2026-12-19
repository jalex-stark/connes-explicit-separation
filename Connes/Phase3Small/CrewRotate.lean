import Connes.Phase3Small.CrewMeasure
import Connes.Phase3Small.BirchColumn

/-! Conjugating a suppressed-side check through the first control
interchanges the two Bob signs on that side. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Weft Matrix
open Birch (flip flip0 flip1 doubled)
open Win (sign side)
noncomputable section
variable {d k : ℕ} {T Z : Rect d k} {ε h : ℝ}
    {G : Gates} {s : Attempt (page G) T ε} {c : J} {x : Fin 51} {y : Fin 31} {i j b : I}

theorem swap_pair {C A : U d} {V : U k} {Q : Obs k}
    (anti : Anti C A Z h)
    (m : Square.Close ε (C.val*Z) (Z*V.val))
    (e : Square.Close (3*ε) (A.val*Z) (Z*(Q.row 1).val))
    (z : Square.Close ε Z (T*part Q 0 (sign b 0))) :
    Square.Close ((h+12*ε)/2) (C.val*(T*Q.P b)) ((T*Q.P (flip b))*V.val) := by
  have first := ((z.symm.left C).trans m).trans (z.right V)
  have v := ((z.symm.right (Q.row 1)).left C).trans (e.symm.left C)
  have w := ((m.left A).trans (by
    rw [← Matrix.mul_assoc]
    exact e.right V)).trans ((z.right (Q.row 1)).right V)
  have a := Square.Close.neg anti
  rw [neg_neg] at a
  have p := (v.trans a.symm).trans w.neg
  have t := first.add (p.pm (sign b 1))
  apply Tilt.halve
  rw [← Matrix.mul_add,← Matrix.add_mul _ _ V.val,doubled,doubled,flip0,flip1,
    Matrix.mul_add, Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have g : pm (!(sign b 1)) = -pm (sign b 1) := by cases sign b 1 <;> simp [pm]
  rw [g,neg_smul,← smul_neg]
  exact t.mono (by linarith)

theorem rotate {m : ℕ}
    (p : s.Cross m y i j) (e : (page G).Edge x y i j false)
    (a : ch i c ≠ ch j c) (k : OnSide i j ((page G).color y) (side ((page G).col y) b))
    (n : ℕ) (u : 2*m+6 ≤ n) :
    Square.Close ((n:ℝ)*ε) ((control s c).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P (flip b))*(s.frame.v 0 c).val) := by
  have anti := paired p e a
  have mm := s.frame.mate 0 c
  have t := Square.Close.lproj mm ((s.frame.p 0).pick_proj (together i j))
  rw [L,R,Sharp.u,← Matrix.mul_assoc,Obs.row,← Obs.pick_comm,Matrix.mul_assoc,
    ← Matrix.mul_assoc _ T, Obs.split_pair _ e.ne, Matrix.add_mul] at t
  have h := s.pair e
  rw [Attempt.edge,e.sum,Obs.shift_move,twist,if_neg (by decide)] at h
  have z := s.side_test y k
  have same : Attempt.sideBit (page G) y (side ((page G).col y) b) =
      fun c => sign c 0 == sign b 0 := by
    unfold Attempt.sideBit
    exact (show ∀ q : Option J, ∀ b : I, (fun t => decide (side q t = side q b)) =
      fun t => sign t 0 == sign b 0 by intro q b; funext t; revert q b t; decide) _ b
  rw [Obs.split_pair _ e.ne, Matrix.add_mul,same] at z
  have out := swap_pair (b:=b) (Q:=s.Q y) (V:=s.frame.v 0 c) (T:=T)
    (ε:=ε) anti t h z
  apply out.mono
  have z' : 2*(m:ℝ)+6 ≤ n := by exact_mod_cast u
  linarith only [mul_le_mul_of_nonneg_right z' s.pos]

variable (s : Attempt (page G) T ε) (c : J) (y : Fin 31) (b : I)
theorem horizontal (p : (page G).color y = c)
    (e : ∀ i j, (page G).check ((page G).X 0) y i j = true → sign i c = sign j 0) :
    Square.Close ε ((control s c).val*(T*(s.Q y).P b))
      ((T*(s.Q y).P b)*((s.Q y).row 0).val) := by
  have h := (s.test _ _ ((page G).first y)).signs (fun i => sign i c)
    (fun j => sign j 0) (by rw [p]; exact fun _ _ t => t) e
  have v := Square.Close.rproj h ((s.Q y).proj b)
  change Square.Close _ ((control s c).val*T*(s.Q y).P b)
    (T*((s.Q y).row 0).val*(s.Q y).P b) at v
  have w : ((s.Q y).row 0).val * (s.Q y).P b = (s.Q y).P b * ((s.Q y).row 0).val :=
    ((s.Q y).at_right _ _).trans ((s.Q y).at_left (fun i => pm (sign i 0)) b).symm
  rw [Matrix.mul_assoc,Matrix.mul_assoc T,w,← Matrix.mul_assoc T] at v
  exact v.mono (by linarith)

#print axioms swap_pair
#print axioms rotate
#print axioms horizontal
end
end MIPStar.Connes.Phase3Small.Crew
