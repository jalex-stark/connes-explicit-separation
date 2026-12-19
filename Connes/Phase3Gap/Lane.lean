import Connes.Phase3Gap.QuickLink

/-! Only one diagonal error is needed in order to extend a path.
The other corner still carries a right contraction. Keep it in place
until after applying the projection at the end of the path. -/
namespace MIPStar.Connes.Phase3Gap.Lane
open Square Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 16384
variable {n m d k a b t : ℕ} {ε η δ : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y z w : Fin m} {i j l r : I} {f h p q : Bool} {s : Attempt c T ε}

/-- A directed comparison with an arbitrary left tail. -/
def Pass (g : Sharp T ε) (δ : ℝ) (i j : I) (u : U d) :=
  ∀ (v : U d) (P : M d), IsStarProjection P → ∀ {η : ℝ},
    Square.Close η (P * L v (g.atC j)) 0 →
    Square.Close (δ+η) (P * L (v*u) (g.atC i)) 0

theorem pass {g : Sharp T ε} {u : U d} {v : U k}
    (r : Quick.Near g i j u v) (ij : i ≠ j) (e : g.diag i j v ≤ δ) :
    Pass g (5/2*ε+δ) i j u := by
  have p := r.approx ij
  have t : Square.Close δ (g.proxy i j v) (R v (g.atC j) * g.W i j) := by
    rw [Square.Close,Sharp.proxy,R,R,Matrix.add_mul,Matrix.add_mul,add_sub_cancel_right]
    exact e
  intro z P hp η H
  have l := ((p.trans t).left z).lproj hp
  have u' := (H.right v).rproj (g.Wproj i j)
  rw [Matrix.zero_mul, Matrix.zero_mul] at u'
  rw [Square.L_mul]
  apply l.trans
  simpa only [L,R,Matrix.mul_assoc] using u'

def Go (s : Attempt c T ε) (a : ℕ) (x : Fin n) (i j : I) :=
  Pass s.frame (a/2*ε) i j ((s.P x).shift (plus i j))

theorem known (r : s.Cross a y i j) (e : c.Edge x y i j f) :
    Go s (2*a) x i j := by
  obtain ⟨u,h⟩ := Attempt.Exchange.path r e
  intro v P hp η H
  have l := (Square.Close.left h v).lproj hp
  have t := H.right u
  rw [Matrix.zero_mul] at t
  rw [Square.L_mul]
  apply Square.Close.mono _ (show (a:ℝ)*ε+η ≤ ((2*a:ℕ):ℝ)/2*ε+η by push_cast; linarith)
  apply l.trans
  simpa only [L,R,Matrix.mul_assoc] using t

def Dir (s : Attempt c T ε) (a : ℕ) (y : Fin m) (i j : I) :=
  s.Direction (a/2*ε) y i j

theorem go (r : Dir s a y i j) (e : c.Edge x y i j f) :
    Go s (a+5) x i j := by
  have t := pass (Quick.near s e) e.ne (δ:=(a:ℝ)/2*ε) r
  intro v P hp η H
  have w := t v P hp H
  apply Square.Close.mono _ (show 5/2*ε+(a:ℝ)/2*ε+η ≤ ((a+5:ℕ):ℝ)/2*ε+η by
    push_cast
    linarith)
  cases f
  · exact w
  · rw [Attempt.edge,← mul_twist,twist,if_pos rfl,Square.L_neg,Matrix.mul_neg] at w
    simpa only [neg_zero,neg_neg] using w.neg

theorem link (u : Go s a x i r) (v : Go s b x r l) :
    Go s (a+b) x i l := by
  intro z P hp η H
  have g := u _ P hp (v z P hp H)
  rw [mul_assoc,Obs.shift_mul,plus_flip (plus r l),plus_chain] at g
  apply g.mono
  push_cast
  linarith

theorem via (il : i ≠ l) (u : c.Edge x y i j f) (v : c.Edge x w l j h)
    (a₁ : Go s a x i l) : Dir s (a+10) y i j := by
  have z := (Quick.near s v).off v.ne il u.ne
  have k := a₁ (s.edge x l j h) _ ((s.frame.p 0).Eproj i) z
  have U := (Quick.near s u).diagonal u.ne
  have g : s.edge x l j h * (s.P x).shift (plus i l) = twist (h ^^ f) (s.edge x i j f) := by
    rw [Attempt.edge,Attempt.edge,← twist_mul,twist_xor,Obs.shift_mul,
        plus_flip (plus l j),plus_chain]
    cases h <;> cases f <;> rfl
  rw [g] at k
  have k' : Square.Close ((a:ℝ)/2*ε+5/2*ε)
      ((s.frame.p 0).E i * L (s.edge x i j f) (s.frame.atC i)) 0 := by
    unfold twist at k
    split at k
    · rw [Square.L_neg,Matrix.mul_neg] at k
      simpa only [neg_neg,neg_zero] using k.neg
    · exact k
  have j' := (U.symm.trans k').mono
      (show 5/2*ε+((a:ℝ)/2*ε+5/2*ε) ≤ ((a+10:ℕ):ℝ)/2*ε by push_cast; linarith)
  rw [Square.Close,sub_zero] at j'
  exact j'

theorem cross (u : Dir s a y i j) (v : Dir s b y j i)
    (lo : 3 ≤ t) (cost : a^2 + b^2 + 20*t ≤ 4*t^2+25) :
    s.Cross t y i j := by
  intro x f e
  have p := s.pos
  have low : (3:ℝ) ≤ t := by exact_mod_cast lo
  have r : (a:ℝ)^2 + (b:ℝ)^2 + 20*t ≤ 4*(t:ℝ)^2+25 := by exact_mod_cast cost
  have l : 0 ≤ ((t:ℝ)-5/2)*ε := mul_nonneg (by linarith only [low]) p
  apply ((Quick.near s e).exchange e.ne (a:=a/2*ε) (b:=b/2*ε) u v l ?_).mono (by linarith)
  linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg ε)]

#print axioms pass
#print axioms known
#print axioms go
#print axioms via
#print axioms cross
end
end MIPStar.Connes.Phase3Gap.Lane
