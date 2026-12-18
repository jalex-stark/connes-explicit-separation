module

public import Connes.WireWin

@[expose] public section
/-! WIRE §2. Exactly the side in the old test suffices, even though
the other side of the binary measurement may carry a different label. -/
namespace MIPStar.Connes.Wire

open Square Trit
open Win hiding K size
noncomputable section

theorem face_bad (m : J) (p : K) (a b : I) (r : Option J) (f : Bool)
    (e : side r a = p) (v : (sign b 1 ^^ f) ≠ sign a 1) :
    bob r m a (ends m p).1 +
      Win.pm f * (Win.pm (sign b 1) * bob r m a (ends m p).2) = 0 := by
  rw [bob,bob,e,edge_left,edge_right]
  exact (show ∀ a b f, (b ^^ f) ≠ a →
    (1 : ℤ) + Win.pm f * (Win.pm b * Win.pm a) = 0 by decide) _ _ _ v

theorem touches : ∀ j b, let t := label j (Trit.bit (colsign b j 0)) 0
    let e := ends j (side (some j) b)
    gray t = e.1 ∨ gray t = e.2 := by decide

variable {G : Type} [Group G] {n m : ℕ} {c : Board n m}
  {z : Fin m → K → G} {v : Fin n → I → G} {l : G}

attribute [local irreducible] effect in
theorem direct (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l) (h : c.Fits l z v)
    (x : Fin n) (y : Fin m) (a b : I) (q : c.row x = none)
    (e : c.check x y (label (c.color y) (send c (x,c.color y) b) 0) a = false) :
    effect .L (boxPot (c.color y) (z y)) 2 (bob (c.col y) (c.color y) a)
      (right c v (x,c.color y) b (state l)) = 0 := by
  by_cases t : side (c.col y) a = side (some (c.color y)) b
  · have w : sign (label (c.color y) (send c (x,c.color y) b) 0) (c.color y) =
        sign b 1 := by
      have k : ∀ j a, sign (label j (Trit.bit a) 0) j = a := by decide
      rw [send_sign q,k]
    simp only [Board.check,q,w] at e
    cases g : c.slot x (c.color y) (side (c.col y) a) with
    | none => simp [g] at e
    | some u =>
      obtain ⟨y',f⟩ := u
      simp only [g,decide_eq_false_iff_not,not_or,ne_eq,not_not] at e
      obtain ⟨ey,e⟩ := e
      subst y'
      have k : edgeValue c v x (c.color y) (side (some (c.color y)) b) =
          (if f then l else 1)*z y (side (some (c.color y)) b) := by
        rw [← t]
        have u := h x (c.color y) (side (c.col y) a)
        rw [g] at u
        simp only [edgeValue,q,rowPot,ite_true]
        exact u
      unfold right bob
      apply edge_zero h2 hc _ _ _ _ _ _ _ f
      · rw [boxPot_edge,k,← mul_assoc]
        cases f <;> simp [h2]
      · exact face_bad _ _ _ _ _ _ t e
  · exact side_zero hc _ _ _ _ _ _ _ t

attribute [local irreducible] effect in
theorem shadow (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    (u : ∀ y j, c.col y = some j → ∀ p, z y p = 1) (h : c.Fits l z v)
    (x : Fin n) (y : Fin m) (a b : I)
    (e : c.check x y (label (c.color y) (send c (x,c.color y) b) 0) a = false) :
    effect .L (boxPot (c.color y) (z y)) 2 (bob (c.col y) (c.color y) a)
      (right c v (x,c.color y) b (state l)) = 0 := by
  cases q : c.row x with
  | none => exact direct h2 hc h _ _ _ _ q e
  | some i =>
    cases g : c.col y with
    | some j =>
      have f := c.matchCol y j g
      have a' : a ≠ b := by
        intro r
        subst a
        have k : ∀ j a, sign (label j (Trit.bit a) 0) j = a := by decide
        simp only [Board.check,q,g,f,send,mode,Option.getD_some,k,beq_self_eq_true] at e
        contradiction
      have z' : z y = edgeValue c v x j := by
        funext p
        rw [u _ _ g,frame_value q]
      unfold right
      simp only [f,z']
      exact copy_zero hc _ _ _ _ _ a'
    | none =>
      have f : side (c.col y) a ≠ side (some (c.color y)) b := by
        intro r
        simp only [Board.check,q,g,decide_eq_false_iff_not,not_or,ne_eq,not_not] at e
        obtain ⟨rfl,e1,e2⟩ := e
        rw [g] at r
        simp only [send,mode,q,Option.getD_some,r] at e1 e2
        exact (touches (c.color y) b).elim e1 e2
      rw [g] at f
      exact side_zero hc _ _ _ _ _ _ _ f

#print axioms shadow

end
end MIPStar.Connes.Wire
