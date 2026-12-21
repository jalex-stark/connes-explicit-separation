import Connes.Phase3Gap.Layer
import Deprecated.Connes.Phase3Gap.Parity
import Deprecated.Connes.Phase3Small.FastLift
import Deprecated.Connes.BlockWing.Stage
import Deprecated.Connes.Prism.Sound

/-! Declarations formerly in `Connes.Phase3Gap.Layer` that no main theorem uses. -/

/-! A transport step for a sparse set of question pairs, with arbitrary finite
payload alphabets. The two budgets are the cost of a whole bit mismatch and
the cost of one rejected payload rectangle. Only a representative of each
row and column needs to have all its comparisons available. -/
namespace MIPStar.Connes.Phase3Gap
open Square Matrix AltPort Finset Mux Phase3Small
open Tradeoff.SingleRect (cut' pair' pairB')
open Double (bitA bitB join)
open Nine (twice both read_pull)
open Duo (edge)
noncomputable section
variable {d k : ℕ} {X Y A B Z W : Type} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype Z] [Fintype W]
  {T : Rect d k} {δ θ : ℝ}

namespace Grid
variable (g : Grid X Y)

end Grid

variable {m : Mask X Y} {g : Grid X Y}
    {V : Test (X × I) (Y × I) A B}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

theorem Errors.links (s : Errors m (g.check V) P Q T δ) :
    Links m g P Q T (283/200 * δ) := by
  refine ⟨mul_nonneg (by norm_num) s.pos,?_⟩
  intro x y h b
  let u := bitA (g.c y)
  let v := bitB (g.c y) (g.r x)
  have r (l j : Bool) (ne : l ≠ j) :
      size ((cut' (P x) u).P l * T * (cut' (Q y) v).P j) ≤ δ := by
    rw [cut', cut', twice, twice]
    apply s.hit x y h
    intro a t ha ht
    have bad : u a.1 ≠ v t.1 := fun eq => ne (ha.symm.trans (eq.trans ht))
    simp [Grid.check, show bitA (g.c y) a.1 ≠ bitB (g.c y) (g.r x) t.1 from bad]
  exact paired _ _ _ _ s.pos (r b (!b) (by cases b <;> decide)) (r (!b) b (by cases b <;> decide))

namespace Links
variable (s : Links m g P Q T θ) (v : g.Covers m)

end Links

theorem transport (s : Errors m (g.check V) P Q T δ) (t : Links m g P Q T θ)
    (v : g.Covers m) (ht : size T = 1) (he : 5000*(2*θ) ≤ 1) {ρ : ℝ}
    (bound : 278*θ + 3*δ ≤ ρ) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass m) V P' Q' T' ρ := by
  obtain ⟨l⟩ := fast_exists (t.snap v) ht he
  refine ⟨l.state, fun u => l.left (g.r u.1,u.2) ((P u.1).post Prod.snd),
    fun w => l.right (g.c w.1,w.2) ((Q w.1).post Prod.snd), l.norm, ⟨?_,?_⟩⟩
  · linarith only [s.pos,t.pos,bound]
  intro U H _ _ _ _ u w e f h a b bad
  rw [FastLift.left,FastLift.right,read_pull,read_pull]
  apply le_trans _ (show 127*(2*θ)+3*(8*θ+δ) ≤ ρ by linarith only [bound])
  have hp : 0 ≤ 8*θ+δ := by linarith only [s.pos,t.pos]
  apply l.send _ _ e.2 _ _ _ _ hp
  rw [twice,twice]
  have r := (((t.replace v u.1 w.1 u.2 w.2).lproj
    (((P u.1).post (f ∘ Prod.snd)).proj a)).rproj
      (((Q w.1).post (h ∘ Prod.snd)).proj b)).bound
  exact r.trans (add_le_add (s.preimage u.1 w.1 u.2 w.2 e.1 f h a b bad) le_rfl
    |>.trans (add_comm δ (8*θ)).le)

open Crown

/-- The first layer uses raw probabilities, so its bit budget and its
rectangle budget coincide. Answer decoding can depend on the question. -/
theorem initial (g : Grid X Y) (V : Test (X × I) (Y × I) A B)
    (F : X → Z → I × A) (H : Y → W → I × B)
    {G : Game X Y Z W} (hv : ∀ x y a b, G.V x y a b = g.check V x y (F x a) (H y b))
    {C : Corr X Y Z W} (hc : C.IsProb) {r w : ℕ}
    (hm : ∀ x y, missProb G C x y ≤ 2^w * tiny (r*2+w))
    (p : X → Meter Z d) (q : Y → Meter W k)
    (hr : ∀ x y i j, size ((p x).P i * T * (q y).P j)^2 = C x y i j) :
    let P' := fun x => (p x).post (F x)
    let Q' := fun y => (q y).post (H y)
    Errors full (g.check V) P' Q' T (tiny r) ∧ Links full g P' Q' T (tiny r) := by
  refine ⟨⟨(tiny_pos _).le,?_⟩,⟨(tiny_pos _).le,?_⟩⟩
  · intro U L _ _ _ _ x y _ f h a b bad
    apply to_amplitude (w:=w) (rectHSNorm_nonneg _ _)
    rw [twice,twice,coarse_sq]
    apply le_trans _ (hm x y)
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hr,hv]
    split
    · rename_i h₁
      rw [bad _ _ h₁.1 h₁.2, if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  · intro x y _ s
    rw [cut',cut',twice,twice,twice,twice]
    apply parity_close _ _ _ _ _ s (hr x y) _ (hm x y)
    intro a b h
    rw [hv, Grid.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

theorem first_layer (g : Grid X Y) (V : Test (X × I) (Y × I) A B)
    (F : X → Z → I × A) (H : Y → W → I × B)
    {G : Game X Y Z W} (hv : ∀ x y a b, G.V x y a b = g.check V x y (F x a) (H y b))
    {C : Corr X Y Z W} (hc : C.IsProb) {r w : ℕ} (large : 14 ≤ r)
    (hm : ∀ x y, missProb G C x y ≤ 2^w * tiny (r*2+w))
    (p : X → Meter Z d) (q : Y → Meter W k)
    (hr : ∀ x y i j, size ((p x).P i * T * (q y).P j)^2 = C x y i j)
    (ht : size T = 1) :
    ∃ (T' : Rect d k) (P' : X × I → Meter A d) (Q' : Y × I → Meter B k),
      size T' = 1 ∧ Errors (g.pass full) V P' Q' T' (281*tiny r) := by
  have h := initial g V F H hv hc hm p q hr
  apply transport h.1 h.2 ⟨fun _ _ => trivial,fun _ _ => trivial⟩ ht _ (by linarith)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num : (5000 : ℝ)*2 ≤ 2^14) (tiny_pos _).le).trans
    ((tiny_mul (k:=0) (by omega)).trans (tiny_one 0))

end
end MIPStar.Connes.Phase3Gap
