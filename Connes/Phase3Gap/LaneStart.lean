import Connes.Phase3Gap.QuickLink

/-! A side and its reference shift are tested against the identical
mask. Compare before returning from that mask to Alice's two corners. -/
namespace MIPStar.Connes.Phase3Gap.Lane
open Square Square.Attempt Win Matrix AltPort
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16384
variable {n m d k a b t : ℕ} {ε η : ℝ} {T : Rect d k} {c : Board n m}
  {x : Fin n} {y w : Fin m} {i j l r : I} {f : Bool} {s : Attempt c T ε} {V : U d}

theorem agree (g : Sharp T ε) (u v : U d) (ij : i ≠ j) (A : M k)
    (m : Square.Close (ε/2) ((g.p 0).pick (together i j)*T) (T*A))
    (q : Square.Close (ε+ε) (L u T * A) (L v T * A)) :
    AtVec (g.atC i) (4*ε) u v := by
  rw [Obs.split_pair _ ij,Matrix.add_mul] at m
  change Square.Close (ε/2) (g.atC i+g.atC j) (T*A) at m
  rw [L,L,Matrix.mul_assoc,Matrix.mul_assoc] at q
  have p := (((m.L u).trans q).trans (m.symm.L v)).rproj (g.Wproj i j)
  have t := Quick.two g ij
  have l := t.L u
  have r := t.L v
  rw [L,L,← Matrix.mul_assoc] at l r
  exact ((l.trans p).trans r.symm).mono (by linarith)

theorem compare (s : Attempt c T ε) (z : J) (e : c.Edge x (c.Y z) i j f) :
    AtVec (s.frame.atC i) (4*ε) (s.edge x i j f) (s.frame.F (plus i j)) := by
  have n := e.ne
  have r := e.tested
  have w := e.sum
  obtain ⟨a,p,h,hf⟩ := e
  apply agree s.frame _ _ n _ (Quick.side_charge s _ h)
  apply Square.Close.trans (Y:=R (s.B (c.Y z)) T * (s.Q (c.Y z)).pick (sideBit c (c.Y z) p))
  · rw [Attempt.edge,w,Trial.row_edge]
    apply Square.Close.mono _ (show 2*(ε/2) ≤ ε by linarith)
    apply (s.test x (c.Y z) r).spin _ (fun b => sign b 1) _ (fun _ _ t => congrArg (· ^^ f) t)
    intro l b w v
    have t := of_decide_eq_true v
    simpa [Board.check,a,t,hf] using w
  · rw [w,c.colorY,Sharp.F,Obs.shift_move]
    apply Square.Close.symm
    apply Square.Close.mono _ (show 2*(ε/2) ≤ ε by linarith)
    apply (s.frame.test 1 z).spin _ (fun b => sign b 1) _ (fun _ _ t => t)
    intro a b v _
    simpa [colsign] using beq_iff_eq.mp v

theorem first (s : Attempt c T ε) (z : J) (i j : I) : s.Cross 9 (c.Y z) i j := by
  intro x f e
  have h := compare s z e
  have u := Shortcut.shift s.frame (plus i j) i
  rw [plus_flip (plus i j) i, plus_left,e.sum,c.colorY,Sharp.B_move,Sharp.v,Obs.col_middle] at u
  rw [e.sum,c.colorY] at h
  apply (h.to_step u).mono
  push_cast
  linarith

def Clear (s : Attempt c T ε) (a : ℕ) (x : Fin n) (i j : I) :=
  Step (a*ε) s.Z s.Z (s.ray x i j false) 1

theorem forward (s : Attempt c T ε) {z : J} (u : c.Edge x (c.Y z) i j false) :
    Clear s (4+2*Quick.cost j) x i j := by
  have q := (Quick.transport (compare s z u.flip) (Quick.incoming s j)).left (s.frame.F i)
  rw [Attempt.edge,plus_flip j i,← mul_assoc,← mul_assoc,Sharp.F_mul,
    show plus (plus i j) j = i by rw [plus_flip (plus i j) j,plus_flip i j,plus_left],Sharp.F_mul,
    plus_self,Sharp.F_zero] at q
  apply (q.to_step (Step.one _)).mono
  push_cast
  linarith

theorem back (s : Attempt c T ε) {z : J} (u : c.Edge x (c.Y z) i j false) :
    Clear s (4+2*Quick.cost i) x i j := by
  have p := forward s u.flip
  unfold Clear at p
  have q := p.inv
  rwa [Attempt.ray_inv,inv_one] at q

theorem two {p q : ℕ} (v : s.Hit (b*ε) x w l r f)
    (one : Clear s p x i l) (other : Clear s q x r j) :
    s.Rep ε (p+q+b) w l r (s.ray x i j f) := by
  have h := ((Step.comp one (show Step (b*ε) _ _ _ _ from v))).comp other
  rw [Attempt.ray_chain,Attempt.ray_chain,Bool.false_xor,Bool.xor_false,one_mul,mul_one] at h
  apply h.mono
  push_cast
  linarith

theorem right {p : ℕ} (v : s.Hit (b*ε) x w i r f) (one : Clear s p x r j) :
    s.Rep ε (p+b) w i r (s.ray x i j f) := by
  have h := (show Step (b*ε) _ _ _ _ from v).comp one
  rw [Attempt.ray_chain,Bool.xor_false,mul_one] at h
  apply h.mono
  push_cast
  linarith

theorem left {p : ℕ} (v : s.Hit (b*ε) x w l j f) (one : Clear s p x l i) :
    s.Rep ε (p+b) w l j (s.ray x i j f) := by
  have h := (right v.flip one).reverse
  rwa [Attempt.ray_inv] at h

theorem continueRep {p : ℕ} (h : s.Rep ε t y i j V) (u : s.Hit (a*ε) x y i j f)
    (v : s.Rep ε p w l r (s.ray x i j f)) :
    s.Rep ε (t+a+p) w l r V := by
  apply ((Step.same h u).to_step v).mono
  push_cast
  linarith

theorem close {p : ℕ} (h : Clear s p x i j) :
    AtVec s.Z (p*ε) (s.ray x i j false) 1 := by
  simpa only [add_zero] using Step.same h (Step.one _)

#print axioms compare
#print axioms first
#print axioms forward
#print axioms continueRep
end
end MIPStar.Connes.Phase3Gap.Lane
