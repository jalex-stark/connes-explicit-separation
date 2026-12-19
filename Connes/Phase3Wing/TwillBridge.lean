import Connes.Phase3Wing.TwillLayer

/-! For the inner square, the nine central comparisons may use shorter
paths than the comparisons used by the other questions. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Mux Phase3Small Phase3Gap
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {T : Rect d k} {δ θ η : ℝ}
    {m n : Mask X Y} {g : Grid X Y}
    {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

def flat (s : Snap T (2*η)) (p : 0 ≤ η) : Gauge s (10*η) η (9*η) where
  ρ := fun _ _ => 2*η
  a := mul_nonneg (by norm_num) p
  b := p
  c := mul_nonneg (by norm_num) p
  mate i j := from_pick s i j (s.link i j true)
  shift j := by
    simp only [massCost,colCost,Fin.sum_univ_three]
    linarith
  keep j b := by
    have h := s.link 0 j b
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
    exact h
  fix j := by
    simp only [colCost,rowCost,Fin.sum_univ_three]
    linarith

theorem flat_price (p : 0 ≤ η) : Orbit.drift (10*η) η (9*η) ≤ 212*η := by
  unfold Orbit.drift Orbit.cost
  linarith only [p]

theorem calibrated
    (s : Errors m (g.check V) P Q T δ) (t : Links m g P Q T θ)
    (v : g.Covers (g.indirect m))
    (u : Links n g P Q T η) (h : ∀ i j, n (g.x i) (g.y j))
    {a b c : ℝ} (r : Gauge (u.core h) a b c) (ht : size T = 1) (he : 1000*a ≤ 1)
    {ρ : ℝ} (bound : Orbit.drift a b c + 72*θ + 3*δ ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ := by
  obtain ⟨l⟩ := Orbit.transfer_exists r ht he
  refine ⟨l.state, fun x => l.left (g.r x.1,x.2) ((P x.1).post Prod.snd),
    fun y => l.right (g.c y.1,y.2) ((Q y.1).post Prod.snd), l.norm, ⟨?_,?_⟩⟩
  · unfold Orbit.drift Orbit.cost at bound
    linarith only [s.pos,t.pos,r.a,r.b,r.c,bound]
  intro U H _ _ _ _ x y e f z i j bad
  rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
  apply le_trans _ (show Orbit.drift a b c+3*(8*(3*θ)+δ) ≤ ρ by linarith only [bound])
  have hp : 0 ≤ 8*(3*θ)+δ := by linarith only [s.pos,t.pos]
  apply l.send _ _ e.2 _ _ _ _ hp
  rw [twice,twice]
  have r := (((t.hop.replace v x.1 y.1 x.2 y.2).lproj
    (((P x.1).post (f ∘ Prod.snd)).proj i)).rproj
      (((Q y.1).post (z ∘ Prod.snd)).proj j)).bound
  exact r.trans (add_le_add (s.preimage x.1 y.1 x.2 y.2 e.1 f z i j bad) le_rfl
    |>.trans (add_comm δ (8*(3*θ))).le)

theorem bridged
    (s : Errors m (g.check V) P Q T δ) (t : Links m g P Q T θ)
    (v : g.Covers (g.indirect m)) (u : Links n g P Q T η)
    (h : ∀ i j, n (g.x i) (g.y j)) (ht : size T = 1) (he : 5000*(2*η) ≤ 1)
    {ρ : ℝ} (bound : 212*η + 72*θ + 3*δ ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ :=
  calibrated s t v u h (flat _ u.pos) ht (by linarith only [he])
    (by linarith only [flat_price u.pos,bound])

#print axioms calibrated
#print axioms bridged
end
end MIPStar.Connes.Phase3Wing.Twill
