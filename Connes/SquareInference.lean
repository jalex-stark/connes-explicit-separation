module

public import Connes.SquareProxy

@[expose] public section
/-! LINEAR §2. Derive one diagonal bound by comparing two proxies after
following a path of tested exchanges. -/
namespace MIPStar.Connes.Square

open Matrix ThomGame.Analysis
noncomputable section
variable {d k : ℕ} {ε a : ℝ} {T X Y : Rect d k} {i j l : I}
  {x y z : U d} {s t v : U k}

theorem Step.signed (p : Step a X Y z v) (f : Bool) : Step a X Y (twist f z) (twist f v) := by
  cases f
  · exact p
  change Close a (L (-z) X) (R (-v) Y)
  rw [L_neg,R_neg]
  exact Close.neg p

/-- If the two unavailable sides meet at j, the endpoint i has a
small diagonal. No leakage estimate at the j endpoint has been used. -/
theorem Magic.Pair.infer_diag {g : Magic T ε} (p : g.Pair i j x s)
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
theorem Magic.Pair.copy {g : Magic T ε} (p : g.Pair i j x s)
    (q : g.Pair i j y s) (ij : i ≠ j) (m : Step a (g.atC i) (g.atC j) y s) :
    Step (8*ε+a) (g.atC i) (g.atC j) x s :=
  (p.change q ij).to_step m

#print axioms Magic.Pair.infer_diag
#print axioms Magic.Pair.copy

end
end MIPStar.Connes.Square
