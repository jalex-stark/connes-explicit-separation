import Connes.Phase3Small.DoryPair

/-! The Bob side projection drops the error terms ending at the
other two coordinates, while the last corner selector drops the
transport ending at the other member of this side. -/
namespace MIPStar.Connes.Phase3Small.Dory
open Square Matrix Crew Oar Phase3Gap
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16384
variable {d k : ℕ} {T X Y Z R : Rect d k} {ε a b c f : ℝ}
  {s : Attempt (page first) T ε} {y : Fin 31} {i j l r : I} {n : ℕ}
  {P Q H : U d} {G : U k} {p : K}

abbrev cut (s : Attempt (page first) T ε) (y : Fin 31) (p : K) :=
  (s.Q y).pick (Attempt.sideBit (page first) y p)

theorem cut_proj (s : Attempt (page first) T ε) (y : Fin 31) (p : K) :
    IsStarProjection (cut s y p) := (s.Q y).pick_proj _

theorem commute (s : Attempt (page first) T ε) (y : Fin 31) (p : K) (X : Rect d k) :
    X*(s.B y).val*cut s y p = X*cut s y p*(s.B y).val := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Attempt.B,Obs.row,cut,Obs.pick_comm]

theorem retained (s : Attempt (page first) T ε) (e : OnSide i j ((page first).color y) p) :
    Square.Close ε (s.frame.atC i) (s.frame.atC i*cut s y p) := by
  have h := different _ _ _ _ e
  have u := s.side_test y e
  rw [Obs.split_pair _ h,Matrix.add_mul] at u
  change Square.Close ε (s.frame.atC i+s.frame.atC j) (T*cut s y p) at u
  have q := u.lproj ((s.frame.p 0).Eproj i)
  rw [Matrix.mul_add,Tiller.self,Tiller.miss s h,add_zero,← Matrix.mul_assoc] at q
  exact q

theorem dropped (s : Attempt (page first) T ε) (e : OnSide i j ((page first).color y) p)
    (u : l ≠ i ∧ l ≠ j) :
    Square.Close ε (s.frame.atC l*cut s y p) 0 := by
  have h := different _ _ _ _ e
  have r := s.side_test y e
  rw [Obs.split_pair _ h,Matrix.add_mul] at r
  change Square.Close ε (s.frame.atC i+s.frame.atC j) (T*cut s y p) at r
  have q := r.symm.lproj ((s.frame.p 0).Eproj l)
  rw [Matrix.mul_add,Tiller.miss s u.1,Tiller.miss s u.2,add_zero,← Matrix.mul_assoc] at q
  exact q

theorem balance (w : Square.Close a (X-Y) (Z-R))
    (g : Square.Close b Y 0) (q : Square.Close c Z 0) (h : Square.Close f R 0) :
    Square.Close (0+b+a+(c+f)) X 0 := by
  have m := sub (Square.Close.refl X) g
  have t := sub q h
  rw [sub_zero] at m t
  exact (m.symm.trans w).trans t

theorem vanish (e : OnSide i j ((page first).color y) p)
    (u : l ≠ i ∧ l ≠ j) (w : Square.Close a X (P.val*s.frame.atC l)) :
    Square.Close (a+ε) (X*cut s y p) 0 := by
  have z := (dropped s e u).left P
  rw [Matrix.mul_zero,← Matrix.mul_assoc] at z
  exact (w.rproj (cut_proj s y p)).trans z

theorem endpoint (e : OnSide i j ((page first).color y) p)
    (w : Square.Close a X (P.val*s.frame.atC j)) :
    Square.Close (a+ε+ε) (X*cut s y p*s.frame.W i j) 0 := by
  have q := (retained s e.flip).symm.left P
  rw [← Matrix.mul_assoc] at q
  have v := ((w.rproj (cut_proj s y p)).trans q).rproj (s.frame.Wproj i j)
  have z := (s.frame.W_drop (different _ _ _ _ e)).symm.left P
  rw [Matrix.mul_zero,← Matrix.mul_assoc] at z
  exact v.trans z

theorem connect (e : OnSide i j ((page first).color y) p)
    (u : l ≠ i ∧ l ≠ j) (v : r ≠ i ∧ r ≠ j)
    (w : Square.Close a (s.frame.atC i*(s.B y).val - s.frame.atC i*G.val*(s.B y).val) (Y-Z))
    (g : Step b (s.frame.atC l) (s.frame.atC i) P G)
    (q : Square.Close c Y (Q.val*s.frame.atC j)) (h : Square.Close f Z (H.val*s.frame.atC r))
    (t : ε+(0+(b+ε)+a+(c+ε+ε+(f+ε))) ≤ (n:ℝ)/2*ε) :
    Lane.Dir s n y i j := by
  have h1 := (retained s e).right (s.B y)
  rw [← commute] at h1
  have h2 := (vanish (s:=s) (P:=P) e u (Square.Close.symm g)).right (s.B y)
  rw [Matrix.zero_mul,← commute] at h2
  have h3 := endpoint (s:=s) (P:=Q) e q
  have h4 := (vanish (s:=s) (P:=H) e v h).rproj (s.frame.Wproj i j)
  rw [Matrix.zero_mul] at h4
  have h5 := h2.rproj (s.frame.Wproj i j)
  rw [Matrix.zero_mul] at h5
  have k := (w.rproj (cut_proj s y p)).rproj (s.frame.Wproj i j)
  simp only [Matrix.sub_mul] at k
  have z := ((h1.rproj (s.frame.Wproj i j)).trans (balance k h5 h3 h4)).mono t
  rw [Square.Close,sub_zero] at z
  exact z

#print axioms connect
end
end MIPStar.Connes.Phase3Small.Dory
