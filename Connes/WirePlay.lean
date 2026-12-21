import Connes.WireGame
import Connes.TritTest
import Connes.TritPad
import Connes.SquarePrecision

/-! WIRE §3. Extract one projection per binary answer. The dilation
gives a single rectangular state throughout. -/
namespace MIPStar.Connes.Wire

open Square Matrix AltPort Crown Trit
noncomputable section

variable {n m w d k a b : ℕ} {c : Board n m} {s : Plan n w}
  {T : Rect d k} {δ : ℝ}

/-- A finite competitor with small amplitude on every failed implication. -/
structure Play (c : Board n m) (s : Plan n w) (T : Rect d k) (δ : ℝ) where
  P : A n m → Obs d
  Q : Fin w → Obs k
  nonneg : 0 ≤ δ
  bad : ∀ r ∈ rules c s, ∀ i j, r.accept i j = false →
    size (face (P r.x) i*T*reply (Q r.y) j) ≤ δ

theorem mismatch (p q : K) (a : J) : (q = p ↔ a ≠ 2) ↔ (q = opp p ↔ a = 2) :=
  (show ∀ p q a, (q = p ↔ a ≠ (2:J)) ↔ (q = opp p ↔ a = 2) by decide) p q a

theorem mirror (P : Obs d) (Q : Obs k) (p : K)
    (e : ∀ a q, ¬(q = p ↔ a ≠ 2) → size (face P a*T*reply Q q) ≤ δ) :
    Square.Close (3*δ) (active P*T) (T*reply Q p) := by
  have h := coincide (T := T) P Q 2 (opp p) (δ := δ)
    (fun a q t => e a q (fun v => t ((mismatch _ _ _).mp v)))
  have g := compl h
  change Square.Close _ ((1-(1-active P))*T) (T*(1-pick (yes Q) (opp p))) at g
  rw [pick_other,sub_sub_cancel,sub_sub_cancel] at g
  exact g

namespace Play
variable (t : Play c s T δ)

def X (x : Fin n) (p : K) := t.P (mainQ x p)
def Y (y : Fin m) (p : K) := t.P (checkQ y p)
def Z (x : Fin n) (j : J) := t.Q (s.addr x j)
abbrev W (x : Fin n) (j : J) (r : K) := reply (t.Z x j) r
abbrev F (x : Fin n) (p i : K) := face (t.X x p) (slot i)
abbrev G (y : Fin m) (p i : K) := face (t.Y y p) (slot i)

theorem proj (x : Fin n) (j : J) (r : K) : IsStarProjection (t.W x j r) :=
  pick_mul _ (yes_proj _) _

theorem row_mirror (x : Fin n) (p : K) :
    Square.Close (3*δ) (active (t.X x p)*T) (T*t.W x (key c x) p) := by
  apply mirror
  intro a q g
  apply t.bad _ (has_row c s x p _ (key_live c x))
  rw [Bool.eq_false_iff]
  exact fun e => g (require_key _ _ _ _ e)

theorem box_mirror (y : Fin m) (p : K) :
    Square.Close (3*δ) (active (t.Y y p)*T) (T*t.W (c.X 0) (c.color y) (phase (c.color y) p)) := by
  apply mirror
  intro a q g
  apply t.bad _ (has_cal c s y p)
  exact decide_eq_false g

theorem row_test (x : Fin n) (p i : K) {j : J} (e : live c x j = true) (r : K)
    (a : split j (label (key c x) p i) ≠ r) :
    size (t.F x p i*T*t.W x j r) ≤ δ := by
  apply t.bad _ (has_row c s x p j e)
  exact Bool.eq_false_iff.mpr (fun u => a ((require_slot _ _ _ _ _).mp u))

theorem box_test {x : Fin n} {y : Fin m} (f : y ∈ c.choices x) {p i : K} {a : I}
    (h : c.check x y a (box (c.col y) p i) = false) :
    size (t.G y p i*T*t.W x (c.color y) (split (c.color y) a)) ≤ δ := by
  apply t.bad _ (has_box c s x y p f)
  exact (pair_at _ _ _ _ _ _).trans h

#print axioms row_test
#print axioms box_mirror

end Play
end
end MIPStar.Connes.Wire
