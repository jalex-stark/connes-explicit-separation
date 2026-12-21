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

open Crown

#print axioms Links.snap
end
end MIPStar.Connes.Phase3Gap
