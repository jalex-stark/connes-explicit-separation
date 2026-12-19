import Connes.FocusCorner

/-! FOCUS §2. Extraction from two tested sides.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

variable {i j : I}

namespace Sharp

variable (g : Sharp T ε)

/-- Each occurrence can use a different gate unitary. Its Bob sign depends
only on the box. -/
def Pair (i j : I) (x : U d) (s : U k) :=
  Close (3*ε) (L x (g.atC i+g.atC j)) (R s (g.atC i+g.atC j))

theorem Pair.swap {g : Sharp T ε} {x : U d} {s : U k}
    (h : g.Pair i j x s) : g.Pair j i x s := by
  rw [Pair,add_comm]; exact h

theorem compare_pair (h : i ≠ j) (q : Obs k) (c : Bits)
    (a : Close ε ((g.p 0).pick (together i j)*T) (T*q.pick c))
    (p : Obs d) (b : Bits)
    (w : Close ε (L (p.spin b) T*q.pick c) (R (q.row 1) T*q.pick c)) :
    g.Pair i j (p.spin b) (q.row 1) := by
  have m := a
  rw [Obs.split_pair _ h,Matrix.add_mul] at m
  change Close ε (g.atC i+g.atC j) (T*q.pick c) at m
  have t := w
  have eq1 : L (p.spin b) T * q.pick c = L (p.spin b) (T*q.pick c) :=
    Matrix.mul_assoc _ _ _
  have eq2 : R (q.row 1) T * q.pick c = R (q.row 1) (T*q.pick c) := by
    unfold R
    rw [Matrix.mul_assoc,Matrix.mul_assoc,Obs.row,Obs.pick_comm]
  change Close ε (L (p.spin b) T * q.pick c) (R (q.row 1) T * q.pick c) at t
  rw [eq1,eq2] at t
  exact (((m.L _).trans t).trans (m.symm.R _)).mono (by linarith)

#print axioms compare_pair

end Sharp

namespace Sharp
variable {d k : ℕ} {ε a b : ℝ} {T : Rect d k} {i j l : I}
  {x y : U d} {s t : U k}

variable (g : Sharp T ε)

/-- Bob's two operators, applied in the order determined by the test. -/
def proxy (i j : I) (s : U k) := R s (g.atC i + g.atC j) * g.W i j

/-- Directed diagonal error. The first index specifies the corner. -/
def diag (i j : I) (s : U k) := Square.size (R s (g.atC i) * g.W i j)

variable {g}

theorem Pair.approx (p : g.Pair i j x s) (h : i ≠ j) :
    Close (4*ε) (L x (g.atC i)) (g.proxy i j s) := by
  have m := (g.W_pair h).L x
  have t := Close.rproj p (g.Wproj i j)
  rw [L,L,← Matrix.mul_assoc] at m
  exact (m.trans t).mono (by linarith)

theorem Pair.change (p : g.Pair i j x s) (q : g.Pair i j y s) (h : i ≠ j) :
    AtVec (g.atC i) (8*ε) x y :=
  ((p.approx h).trans (q.approx h).symm).mono (by linarith)

theorem Pair.exchange (p : g.Pair i j x s) (h : i ≠ j)
    (u : g.diag i j s ≤ a) (v : g.diag j i s ≤ b) :
    Step (4*ε+(a+b)) (g.atC i) (g.atC j) x s := by
  apply (p.approx h).trans
  have w : g.proxy i j s - R s (g.atC j) =
      R s (g.atC i) * g.W i j - R s (g.atC j) * g.W j i := by
    have r := congrArg (fun q => R s (g.atC j) * q) (g.complement h)
    dsimp at r
    rw [Matrix.mul_add,Matrix.mul_one] at r
    unfold proxy
    rw [R,Matrix.add_mul,Matrix.add_mul]
    unfold R at *
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_assoc,r])
  rw [Close,w]
  exact (size_sub_le _ _).trans (add_le_add u v)

theorem Pair.diagonal (p : g.Pair i j x s) (h : i ≠ j) :
    Close (4*ε) ((g.p 0).E i * L x (g.atC i)) (R s (g.atC i) * g.W i j) := by
  have m := (p.approx h).lproj ((g.p 0).Eproj i)
  unfold proxy R at m
  rw [← Matrix.mul_assoc _ _ (g.W i j), ← Matrix.mul_assoc _ _ s.val,
    atC,atC,Matrix.mul_add,← Matrix.mul_assoc _ _ T,← Matrix.mul_assoc _ _ T,
    ((g.p 0).Eproj i).isIdempotentElem.eq,Obs.Eorth _ h, Matrix.zero_mul,add_zero] at m
  exact m

theorem Pair.off (p : g.Pair i j x s) (h : i ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    Close (4*ε) ((g.p 0).E l * L x (g.atC i)) 0 := by
  have m := (p.approx h).lproj ((g.p 0).Eproj l)
  unfold proxy R at m
  rw [← Matrix.mul_assoc _ _ (g.W i j), ← Matrix.mul_assoc _ _ s.val,
    atC,atC,Matrix.mul_add,← Matrix.mul_assoc _ _ T,← Matrix.mul_assoc _ _ T,
    Obs.Eorth _ li,Obs.Eorth _ lj] at m
  simpa only [Matrix.zero_mul,zero_add] using m

#print axioms Pair.exchange
#print axioms Pair.diagonal
#print axioms Pair.off
end Sharp

variable {a : ℝ} {l : I} {x y z : U d} {s t v : U k}
theorem Sharp.Pair.infer_diag {g : Sharp T ε} (p : g.Pair i j x s)
    (q : g.Pair l j y t) (ij : i ≠ j) (lj : l ≠ j) (il : i ≠ l)
    (path : Step a (g.atC i) (g.atC l) z v) (f : Bool) (e : y * twist f z = x) :
    g.diag i j s ≤ a+8*ε := by
  have w := Close.L (path.signed f) y
  rw [← L_mul,e,LR] at w
  have w' := w.lproj ((g.p 0).Eproj i)
  rw [R,← Matrix.mul_assoc _ _ (twist f v).val] at w'
  have r := (q.off lj il ij).R (twist f v)
  rw [R,R,Matrix.zero_mul] at r
  have k := (((p.diagonal ij).symm.trans w').trans r).mono
    (show 4*ε+a+4*ε ≤ a+8*ε by linarith)
  rw [Close,sub_zero] at k
  exact k

/-- A known occurrence, including a frame flip, is copied within the
same side without an additional comparison on the full state. -/
theorem Sharp.Pair.copy {g : Sharp T ε} (p : g.Pair i j x s)
    (q : g.Pair i j y s) (ij : i ≠ j) (m : Step a (g.atC i) (g.atC j) y s) :
    Step (8*ε+a) (g.atC i) (g.atC j) x s :=
  (p.change q ij).to_step m

#print axioms Sharp.Pair.infer_diag
#print axioms Sharp.Pair.copy

end
end MIPStar.Connes.Square
