import Connes.Phase3Wing.TwillReplace

/-! Preserve bit implications in addition to rejected answer rectangles.
Both estimates use the same state and measurements. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap Crown
open Tradeoff.SingleRect (cut')
open Double (bitA bitB)
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {X Y A B Z W : Type}
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {T : Rect d k} {δ θ : ℝ}

structure Echo (m : Mask X Y) (V : Test X Y A B)
    (P : X → Meter A d) (Q : Y → Meter B k) (T : Rect d k) (θ : ℝ) : Prop where
  pos : 0 ≤ θ
  send : ∀ x y, m x y → ∀ (f : A → Bool) (g : B → Bool),
    (∀ a b, V x y a b = true → f a = g b) → ∀ i,
    Square.Close θ (((P x).post f).P i * T) (T * ((Q y).post g).P i)

variable {g : Grid X Y} {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

theorem Echo.links {m : Mask X Y} (s : Echo m (g.check V) P Q T θ) :
    Links m g P Q T θ := by
  refine ⟨s.pos,?_⟩
  intro x y h b
  rw [cut',cut',twice,twice]
  apply s.send x y h _ _ _ b
  intro a t hv
  rw [Grid.check,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact hv.1

variable [Fintype X] [Fintype Y]
theorem preimage (s : Errors full (g.check V) P Q T δ) (t : Rates g P Q T δ)
    {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    (x : X) (y : Y) (i j : I) (f : A → U) (h : B → H) (a : U) (b : H)
    (bad : ∀ u v, f u = a → h v = b → V (x,i) (y,j) u v = false) :
    let m := t.links.snap (cover g)
    size (((P x).post (f ∘ Prod.snd)).P a *
      ((m.p (g.r x)).P i * T * (m.q (g.c y)).P j) *
      ((Q y).post (h ∘ Prod.snd)).P b) ≤ 5*δ := by
  have r := (((t.replace x y i j).lproj (((P x).post (f ∘ Prod.snd)).proj a)).rproj
    (((Q y).post (h ∘ Prod.snd)).proj b)).bound
  exact r.trans ((add_le_add (s.preimage x y i j trivial f h a b bad) le_rfl).trans
    (by linarith))

set_option maxHeartbeats 1800000 in
theorem transport (s : Errors full (g.check V) P Q T δ) (t : Rates g P Q T δ)
    (ht : size T = 1) (he : 3500*δ ≤ 1) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass full) V P' Q' T' (98*δ) ∧
        Echo (g.pass full) V P' Q' T' (207/2*δ) := by
  obtain ⟨a,b,c,ha,hc,⟨z⟩⟩ := t.gauge
  obtain ⟨l⟩ := Orbit.transfer_exists z ht (by linarith only [ha,he])
  refine ⟨l.state,fun u => l.left (g.r u.1,u.2) ((P u.1).post Prod.snd),
    fun w => l.right (g.c w.1,w.2) ((Q w.1).post Prod.snd),l.norm,
    ⟨mul_nonneg (by norm_num) s.pos,?_⟩,⟨mul_nonneg (by norm_num) s.pos,?_⟩⟩
  · intro U H _ _ _ _ u w e f h i j bad
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply le_trans _ (show Orbit.drift a b c + 3*(5*δ) ≤ 98*δ by linarith only [hc])
    apply l.send _ _ e.2 _ _ _ _ (mul_nonneg (by norm_num) s.pos)
    rw [twice,twice]
    exact preimage s t u.1 w.1 u.2 w.2 f h i j bad
  · intro u w e f h ok i
    rw [Orbit.Transfer.left,Orbit.Transfer.right,read_pull,read_pull]
    apply Square.Close.mono _ (show Orbit.drift a b c + 41/10*(5*δ) ≤ 207/2*δ by
      linarith only [hc])
    apply l.relay _ _ _ _ e.2 i (mul_nonneg (by norm_num) s.pos)
    intro j k hk
    rw [twice,twice]
    apply preimage s t u.1 w.1 u.2 w.2 f h j k
    intro q r hq hr
    exact Bool.eq_false_iff.mpr (fun v => hk (hq.symm.trans ((ok q r v).trans hr)))

variable [Fintype Z] [Fintype W]

theorem first_layer (g : Grid X Y) (V : Test (X × I) (Y × I) A B)
    (F : X → Z → I × A) (H : Y → W → I × B)
    {G : Game X Y Z W} (hv : ∀ x y a b, G.V x y a b = g.check V x y (F x a) (H y b))
    {C : Corr X Y Z W} (hc : C.IsProb) {r : ℕ} (large : 12 ≤ r)
    (hm : (∑ x,∑ y, missProb G C x y) ≤ tiny r ^ 2)
    (p : X → Meter Z d) (q : Y → Meter W k)
    (hr : ∀ x y i j, size ((p x).P i * T * (q y).P j)^2 = C x y i j)
    (ht : size T = 1) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass full) V P' Q' T' (98*tiny r) ∧
        Echo (g.pass full) V P' Q' T' (207/2*tiny r) := by
  obtain ⟨s,⟨t⟩⟩ := initial g V F H hv hc (tiny_pos _).le hm p q hr
  apply transport s t ht
  exact (mul_le_mul_of_nonneg_right (by norm_num : (3500:ℝ) ≤ 2^12) (tiny_pos _).le).trans
    ((tiny_mul (k:=0) (by omega)).trans (tiny_one 0))

#print axioms Echo.links
#print axioms transport
#print axioms first_layer
end
end MIPStar.Connes.Phase3Wing.Twill
