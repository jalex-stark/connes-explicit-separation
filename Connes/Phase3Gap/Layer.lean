import Connes.Phase3Gap.Parity
import Connes.Phase3Small.FastLift
import Connes.Tradeoff.SingleRect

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

structure Grid (X Y : Type) where
  r : X → J
  c : Y → J
  x : J → X
  y : J → Y
  rx : ∀ i, r (x i) = i
  cy : ∀ j, c (y j) = j

abbrev Test (X Y A B : Type) := X → Y → A → B → Bool
abbrev Mask (X Y : Type) := X → Y → Prop
def full : Mask X Y := fun _ _ => True

namespace Grid
variable (g : Grid X Y)

structure Covers (m : Mask X Y) : Prop where
  first : ∀ u j, m u (g.y j)
  last : ∀ i v, m (g.x i) v

def pass (m : Mask X Y) : Mask (X × I) (Y × I) :=
  fun u v => m u.1 v.1 ∧ edge (g.r u.1,u.2) (g.c v.1,v.2)

def check (V : Test (X × I) (Y × I) A B) : Test X Y (I × A) (I × B) :=
  fun x y a b => decide (bitA (g.c y) a.1 = bitB (g.c y) (g.r x) b.1) &&
    V (x,a.1) (y,b.1) a.2 b.2
end Grid

structure Errors (m : Mask X Y) (V : Test X Y A B)
    (P : X → Meter A d) (Q : Y → Meter B k) (T : Rect d k) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  hit : ∀ {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    (x : X) (y : Y), m x y → ∀ (f : A → U) (g : B → H) (a : U) (b : H),
    (∀ i j, f i = a → g j = b → V x y i j = false) →
    size (((P x).post f).P a * T * ((Q y).post g).P b) ≤ δ

structure Links (m : Mask X Y) (g : Grid X Y)
    (P : X → Meter (I × A) d) (Q : Y → Meter (I × B) k)
    (T : Rect d k) (θ : ℝ) : Prop where
  pos : 0 ≤ θ
  link : ∀ (x : X) (y : Y), m x y → ∀ b : Bool,
    Square.Close θ ((cut' (P x) (bitA (g.c y))).P b * T)
      (T * (cut' (Q y) (bitB (g.c y) (g.r x))).P b)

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

def snap : Snap T (2*θ) where
  p i := (P (g.x i)).obs Prod.fst
  q j := (Q (g.y j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  link i j b := by
    rw [pick_obs, pick_obs, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    have h := s.link _ _ (v.first (g.x i) j) b
    rw [g.rx,g.cy] at h
    exact h

def mirrorB (Q : Y → Meter (I × B) k) (g : Grid X Y) (i : J) (a : I) :=
  (cut' (Q (g.y 0)) (bitB 0 i)).P (bitA 0 a) * (cut' (Q (g.y 1)) (bitB 1 i)).P (bitA 1 a)
def mirrorA (P : X → Meter (I × A) d) (g : Grid X Y) (j : J) (b : I) :=
  (cut' (P (g.x 0)) (bitA j)).P (bitB j 0 b) * (cut' (P (g.x 1)) (bitA j)).P (bitB j 1 b)

include s v in
theorem first (x : X) (a : I) :
    Square.Close (2*θ) (((P x).post Prod.fst).P a * T) (T * mirrorB Q g (g.r x) a) := by
  have h := s.link _ _ (v.first x 0) (bitA 0 a)
  have k := s.link _ _ (v.first x 1) (bitA 1 a)
  rw [g.cy] at h k
  rw [mirrorB, ← pair']
  exact join (Meter.proj _ _) (Meter.proj _ _) h k

include s v in
theorem last (y : Y) (b : I) :
    Square.Close (2*θ) (mirrorA P g (g.c y) b * T) (T * ((Q y).post Prod.fst).P b) := by
  have h := s.link _ _ (v.last 0 y) (bitB (g.c y) 0 b)
  have k := s.link _ _ (v.last 1 y) (bitB (g.c y) 1 b)
  rw [g.rx] at h k
  rw [mirrorA, ← pairB' _ (g.c y)]
  exact join (Meter.proj _ _) (Meter.proj _ _) h k

theorem replace (x : X) (y : Y) (a b : I) :
    Square.Close (8*θ)
      (((s.snap v).p (g.r x)).P a * T * ((s.snap v).q (g.c y)).P b)
      (((P x).post Prod.fst).P a * T * ((Q y).post Prod.fst).P b) := by
  have l := s.first v (g.x (g.r x)) a
  have t := s.last v (g.y (g.c y)) b
  rw [g.rx] at l
  rw [g.cy] at t
  have hA := (l.trans (s.first v x a).symm).rproj (((Q (g.y (g.c y))).post Prod.fst).proj b)
  have hB := (t.symm.trans (s.last v y b)).lproj (((P x).post Prod.fst).proj a)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hB
  exact (hA.trans hB).mono (by linarith)

end Links

theorem Errors.preimage (s : Errors m (g.check V) P Q T δ)
    {U H : Type} [Fintype U] [DecidableEq U] [Fintype H] [DecidableEq H]
    (x : X) (y : Y) (i j : I) (e : m x y) (f : A → U) (h : B → H) (a : U) (b : H)
    (bad : ∀ u v, f u = a → h v = b → V (x,i) (y,j) u v = false) :
    size (((P x).post (f ∘ Prod.snd)).P a *
      (((P x).post Prod.fst).P i * T * ((Q y).post Prod.fst).P j) *
      ((Q y).post (h ∘ Prod.snd)).P b) ≤ δ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (((Q y).post _).P b), both, both]
  apply s.hit x y e
  rintro ⟨l,u⟩ ⟨n,v⟩ h1 h2
  simp only [Prod.mk.injEq, Function.comp_apply] at h1 h2
  obtain ⟨hu,rfl⟩ := h1
  obtain ⟨rfl,hv⟩ := h2
  simp only [Grid.check, bad _ _ hu hv, Bool.and_false]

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

#print axioms Links.snap
#print axioms transport
#print axioms first_layer
end
end MIPStar.Connes.Phase3Gap
