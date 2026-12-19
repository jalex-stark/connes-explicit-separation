import Connes.FocusWitness

/-! Shift a corner directly to Bob's side. In two of the three Fourier
terms the path uses exactly the eight other cells of the square, ending
on Bob's operator. It never has to commute past a transported suffix. -/
namespace MIPStar.Connes.Phase3Gap.Shortcut
open Square Matrix Win Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (g : Sharp T ε)
  {j r m : J}

theorem row (p : Obs d) (a : j ≠ r) (b : r ≠ m) (c : j ≠ m) :
    p.row j * p.row r = p.row m := by
  unfold Obs.row
  rw [Obs.spin_mul]
  exact congrArg p.spin (funext ((show ∀ j r m : J, j ≠ r → r ≠ m → j ≠ m →
    ∀ i, (sign i j ^^ sign i r) = sign i m by decide) j r m a b c))

def negative (j : J) := decide (j = 2)

theorem col (j : J) :
    g.v 0 j * g.v 1 j = twist (negative j) (g.v 2 j) := by
  unfold Sharp.v
  rw [Obs.col_mul]
  simp [twist,negative]

theorem drop_middle (j : J) :
    g.v 0 j * g.v 2 j = twist (negative j) (g.v 1 j) := by
  have h := congrArg (fun z => z * g.v 1 j) (col g j)
  dsimp only at h
  rw [mul_assoc,show g.v 1 j*g.v 1 j = 1 from Obs.spin_sq _ _,mul_one] at h
  rw [h,← twist_mul,← twist_mul,mul_assoc,show g.v 1 j*g.v 2 j=g.v 2 j*g.v 1 j from Obs.spin_comm _ _ _,
    ← mul_assoc,show g.v 2 j*g.v 2 j=1 from Obs.spin_sq _ _,one_mul]

theorem eight (a : j ≠ r) (b : r ≠ m) (c : j ≠ m) :
    Step (8*ε) T T (g.u 0 m * g.u 1 j * g.u 0 m) (-(g.v 1 j)) := by
  have e := (g.mate 0 j).comp (((g.mate 0 r).comp (g.mate 1 r)).comp
    ((((g.mate 1 m).comp (g.mate 0 m)).comp (g.mate 2 m)).comp
      ((g.mate 2 r).comp (g.mate 2 j))))
  have col3 : g.v 1 m * g.v 0 m * g.v 2 m = twist (negative m) 1 := by
    rw [show g.v 1 m*g.v 0 m = g.v 0 m*g.v 1 m from Obs.spin_comm _ _ _, col,
      ← twist_mul,show g.v 2 m*g.v 2 m = 1 from Obs.spin_sq _ _]
  have sign : (negative m ^^ negative r ^^ negative j) = true :=
    (show ∀ j r m : J, j ≠ r → r ≠ m → j ≠ m →
      (negative m ^^ negative r ^^ negative j) = true by decide) j r m a b c
  rw [col3,col,← twist_mul (negative m) 1,one_mul,← mul_twist (negative m),← twist_mul (negative r), ← mul_assoc (g.v 2 r) (g.v 2 r) (g.v 2 j),
    show g.v 2 r*g.v 2 r = 1 from Obs.spin_sq _ _,one_mul,
    ← mul_twist,← mul_twist,drop_middle,twist_xor,twist_xor,
    sign,show twist true (g.v 1 j) = -(g.v 1 j) from rfl] at e
  have h : g.u 2 m * (g.u 2 r * g.u 2 j) = 1 := by
    rw [show g.u 2 r*g.u 2 j = g.u 2 m from row _ a.symm c b,Obs.row_sq]
  rw [mul_assoc (g.u 1 m * g.u 0 m),h,mul_one,
    ← mul_assoc (g.u 0 r * g.u 1 r),mul_assoc (g.u 0 r) (g.u 1 r),
    show g.u 1 r*g.u 1 m=g.u 1 j from row _ b c.symm a.symm,
    ← mul_assoc,← mul_assoc,
    show g.u 0 j*g.u 0 r=g.u 0 m from row _ a b c] at e
  exact e.mono (by linarith)

#print axioms eight
end
end MIPStar.Connes.Phase3Gap.Shortcut
