import Connes.Phase3Wing.HeddleRelay

/-! The sparse inner layer simultaneously carries all coarse rectangles
and all sign implications at the same price. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Mux Phase3Small Phase3Gap
open Nine (twice read_pull)
open Twill (Echo)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {T : Rect d k} {δ θ η : ℝ}
    {m n : Mask X Y} {g : Grid X Y}
    {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

theorem preimage (s : Errors m (g.check V) P Q T δ) (t : Links m g P Q T θ)
    (v : g.Covers (g.indirect m)) (x : X) (y : Y) (i j : I)
    (e : m x y) (f : A → Bool) (z : B → Bool)
    (ok : ∀ a b, V (x,i) (y,j) a b = true → f a = z b) (b : Bool) :
    let H := t.hop.snap v
    let U := (H.p (g.r x)).P i * T * (H.q (g.c y)).P j
    Square.Close (8*(3*θ)+283/200*δ) (((P x).post (f ∘ Prod.snd)).P b * U)
      (U*((Q y).post (z ∘ Prod.snd)).P b) := by
  let L := (P x).post (f ∘ Prod.snd)
  let R := (Q y).post (z ∘ Prod.snd)
  let D := ((P x).post Prod.fst).P i * T * ((Q y).post Prod.fst).P j
  have hit (a b : Bool) (h : a ≠ b) : size (L.P a * D * R.P b) ≤ δ := by
    apply s.preimage x y i j e f z a b
    intro u w hu hw
    exact Bool.eq_false_iff.mpr (fun v => h (hu.symm.trans ((ok u w v).trans hw)))
  have q := paired L R D b s.pos (hit b (!b) (by cases b <;> decide))
    (hit (!b) b (by cases b <;> decide))
  have h := (bit_shift L R b (t.hop.replace v x y i j)).bound
  exact h.trans ((add_le_add q le_rfl).trans (add_comm _ _).le)

set_option maxHeartbeats 1900000 in
theorem calibrated
    (s : Errors m (g.check V) P Q T δ) (t : Links m g P Q T θ)
    (v : g.Covers (g.indirect m))
    (u : Links n g P Q T η) (h : ∀ i j, n (g.x i) (g.y j))
    {a b c : ℝ} (r : Gauge (u.core h) a b c) (ht : size T = 1) (he : 1000*a ≤ 1)
    {ρ : ℝ} (bound : Orbit.drift a b c + 72*θ + 3*δ ≤ ρ)
    (bits : Orbit.drift a b c + 57/20 * (8*(3*θ)+283/200*δ) ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ ∧ Echo (g.pass m) V P' Q' T' ρ := by
  obtain ⟨l⟩ := Orbit.transfer_exists r ht he
  have hp : 0 ≤ ρ := by
    unfold Orbit.drift Orbit.cost at bound
    linarith only [s.pos,t.pos,r.a,r.b,r.c,bound]
  refine ⟨l.state,fun x => l.left (g.r x.1,x.2) ((P x.1).post Prod.snd),
    fun y => l.right (g.c y.1,y.2) ((Q y.1).post Prod.snd),l.norm,⟨hp,?_⟩,⟨hp,?_⟩⟩
  · intro U H _ _ _ _ x y e f z i j bad
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply le_trans _ (show Orbit.drift a b c+3*(8*(3*θ)+δ) ≤ ρ by linarith only [bound])
    apply l.send _ _ e.2 _ _ _ _ (by linarith only [s.pos,t.pos])
    rw [twice,twice]
    have w := (((t.hop.replace v x.1 y.1 x.2 y.2).lproj
      (((P x.1).post (f ∘ Prod.snd)).proj i)).rproj
        (((Q y.1).post (z ∘ Prod.snd)).proj j)).bound
    exact w.trans (add_le_add (s.preimage x.1 y.1 x.2 y.2 e.1 f z i j bad) le_rfl
      |>.trans (add_comm δ (8*(3*θ))).le)
  · intro x y e f z ok i
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ bits
    apply relay l _ _ _ _ e.2 i (by linarith only [s.pos,t.pos])
    rw [twice,twice]
    exact preimage s t v x.1 y.1 x.2 y.2 e.1 f z ok i

theorem bridge
    (s : Errors m (g.check V) P Q T (98*δ)) (t : Links m g P Q T (207/2*δ))
    (v : g.Covers (g.indirect m)) (u : Links n g P Q T η)
    (h : ∀ i j, n (g.x i) (g.y j)) (ht : size T = 1) (he : 10000*η ≤ 1)
    {ρ : ℝ} (bound : 212*η + 7746*δ ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ ∧ Echo (g.pass m) V P' Q' T' ρ :=
  calibrated s t v u h (Twill.flat _ u.pos) ht (by linarith only [he])
    (by linarith only [Twill.flat_price u.pos,bound])
    (by linarith only [Twill.flat_price u.pos,bound,s.pos])

#print axioms bridge
end
end MIPStar.Connes.Phase3Wing.Heddle
