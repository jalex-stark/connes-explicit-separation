import Connes.Phase3Wing.TwillBridge

/-! A finite certificate for mixtures of direct and length-three paths.
A central row with cheap comparisons controls the selector price. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Mux Finset Phase3Small Phase3Gap
open Nine (twice read_pull)
noncomputable section
variable {d k : ℕ} {X Y A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {T : Rect d k} {δ θ : ℝ}
    {m : Mask X Y} {g : Grid X Y}
    {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}
    {f : J → J → ℕ} {a b c : ℕ}

def Schedule (g : Grid X Y) (m : Mask X Y) (f : J → J → ℕ) (a b c : ℕ) : Prop :=
  (∀ i j, (m (g.x i) (g.y j) ∧ 1 ≤ f i j) ∨ 3 ≤ f i j) ∧
    ∀ j, (∑ z, ∑ i, f i z) + f 0 j ≤ a ∧ f 0 j ≤ b ∧
      2*(∑ i, f i j)+(∑ z, f 0 z) ≤ c

instance [∀ i j, Decidable (m i j)] : Decidable (Schedule g m f a b c) := by
  unfold Schedule
  infer_instance

namespace Schedule
variable (z : Schedule g m f a b c) (t : Links m g P Q T θ)
  (v : g.Covers (g.indirect m))

include z in
theorem link (i j : J) (u : Bool) :
    let q := t.hop.snap v
    Square.Close (f i j * θ) ((q.p i).pick (fun a => decide (Win.sign a j = u))*T)
      (T*(q.q j).pick (fun a => decide (Win.colsign a j i = u))) := by
  dsimp only
  rw [Links.snap,pick_obs,pick_obs]
  rcases z.1 i j with ⟨h,y⟩|y
  · have e := t.link _ _ h u
    rw [g.rx,g.cy] at e
    apply e.mono
    exact le_mul_of_one_le_left t.pos (by exact_mod_cast y)
  · have e := t.hop.link _ _ (v.first (g.x i) j) u
    rw [g.rx,g.cy] at e
    exact e.mono (mul_le_mul_of_nonneg_right (by exact_mod_cast y) t.pos)

def gauge (z : Schedule g m f a b c) : Gauge (t.hop.snap v) (a*θ) (b*θ) (c*θ) where
  ρ := fun i j => 2*(f i j * θ)
  a := mul_nonneg (by positivity) t.pos
  b := mul_nonneg (by positivity) t.pos
  c := mul_nonneg (by positivity) t.pos
  mate i j := by
    apply from_pick
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact z.link t v i j true
  shift j := by
    have h : (∑ l,∑ i, (f i l:ℝ))+f 0 j ≤ a := by exact_mod_cast (z.2 j).1
    simp only [massCost,colCost,← mul_sum,← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right h t.pos]
  keep j u := (z.link t v 0 j u).mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (z.2 j).2.1) t.pos)
  fix j := by
    have h : 2*(∑ i, (f i j:ℝ))+(∑ k, (f 0 k:ℝ)) ≤ c := by exact_mod_cast (z.2 j).2.2
    simp only [colCost,rowCost,← mul_sum,← sum_mul]
    linarith only [mul_le_mul_of_nonneg_right h t.pos]

include z t v in
theorem send (s : Errors m (g.check V) P Q T δ) (ht : size T = 1)
    (he : 1000*(a*θ) ≤ 1) {ρ : ℝ}
    (bound : Orbit.drift (a*θ) (b*θ) (c*θ) + 72*θ + 3*δ ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ :=
  calibrated s t v t.hop (fun x y => v.first (g.x x) y) (z.gauge t v) ht he bound

#print axioms send
end Schedule
end
end MIPStar.Connes.Phase3Wing.Twill
