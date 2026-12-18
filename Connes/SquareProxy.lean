module

public import Connes.SquarePair

@[expose] public section
/-! LINEAR §2, equations (1) and (2). The errors at two endpoints are
intrinsic to one Bob side and can be paid using different gates. -/
namespace MIPStar.Connes.Square.Magic

open Matrix ThomGame.Analysis
noncomputable section
variable {d k : ℕ} {ε a b : ℝ} {T : Rect d k} {i j l : I}
  {x y : U d} {s t : U k}

variable (g : Magic T ε)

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

end
end MIPStar.Connes.Square.Magic
