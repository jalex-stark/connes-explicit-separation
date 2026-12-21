import Connes.SquareExchange

/-! LINEAR §2. The same proof of the directional rule works for
triangles and squares. Only the length of the known path changes. -/
namespace MIPStar.Connes.Square.Trial

open Win
noncomputable section
variable {n m d k : ℕ} {ε a b : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y y' : Fin m} {i j l w : I} {f h : Bool}

variable (s : Trial c T ε)

/-- Only the existence of a Bob correction is used along a known path. -/
def Path (a : ℝ) (x : Fin n) (i j : I) :=
  ∃ v : U k, Step a (s.frame.atC i) (s.frame.atC j) ((s.P x).shift (plus i j)) v

/-- Directional statement for use in a certificate. -/
def Direction (a : ℝ) (y : Fin m) (i j : I) := s.frame.diag i j (s.B y) ≤ a

variable {s}

theorem Exchange.path (p : s.Exchange a y i j) (e : c.Edge x y i j f) :
    s.Path a x i j := by
  have t := (p x f e).signed f
  rw [edge,twist_xor,Bool.xor_self] at t
  exact ⟨_,t⟩

theorem Path.extend (p : s.Path a x i j) (q : s.Path b x j l) :
    s.Path (a+b) x i l := by
  obtain ⟨u,h⟩ := p
  obtain ⟨v,g⟩ := q
  have t := g.comp h
  rw [add_comm,Obs.shift_mul,plus_flip (plus j l),plus_chain] at t
  exact ⟨_,t⟩

theorem Path.diag (p : s.Path a x i l) (il : i ≠ l)
    (u : c.Edge x y i j f) (v : c.Edge x y' l j h) :
    s.Direction (a+8*ε) y i j := by
  obtain ⟨t,k⟩ := p
  apply (s.pair u).infer_diag (s.pair v) u.ne v.ne il k (h ^^ f)
  rw [edge,edge,← mul_twist,← twist_mul,twist_xor,Obs.shift_mul,
    plus_flip (plus l j),plus_chain]
  cases h <;> cases f <;> rfl

end
end MIPStar.Connes.Square.Trial
