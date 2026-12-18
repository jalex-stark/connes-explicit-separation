module

public import Connes.CrestDelta
public import Connes.SquareAnti

@[expose] public section
/-! Normal-closure certificates on signed words. The same certificates can
be interpreted as group equalities or as estimates on a single vector.
Conjugation pays explicitly for transport by the right factor. -/
namespace MIPStar.Connes.Fuse

variable {G : Type} [Group G] {n : ℕ}

abbrev Letter (n : ℕ) := Fin n × Bool
abbrev Code (n : ℕ) := List (Letter n)

/-- A compact literal encoding for the certificates. Even entries are positive. -/
def digits [NeZero n] (w : List ℕ) : Code n :=
  w.map fun i => (Fin.ofNat n (i/2),i%2 == 1)

def rev (t : Letter n) : Letter n := (t.1,!t.2)

def atom (X : Fin n → G) (t : Letter n) := if t.2 then (X t.1)⁻¹ else X t.1

def scan (X : Fin n → G) : Code n → G
  | [] => 1
  | t::w => atom X t * scan X w

def cancel (t : Letter n) : Code n → Code n
  | [] => [t]
  | a::v => if rev t = a then v else t::a::v

def clean : Code n → Code n := List.foldr cancel []

def back (w : Code n) := w.reverse.map rev

variable (X : Fin n → G)

theorem atom_rev (a : Letter n) : atom X (rev a) = (atom X a)⁻¹ := by
  obtain ⟨i, _ | _⟩ := a <;> simp [rev, atom]

theorem scan_cancel (t : Letter n) (w : Code n) :
    scan X (cancel t w) = atom X t * scan X w := by
  cases w with
  | nil => rfl
  | cons a v =>
    by_cases h : rev t = a
    · subst a
      simp [cancel,scan,atom_rev]
    · simp only [cancel,ite_eq_right h,scan]

theorem scan_clean (w : Code n) : scan X (clean w) = scan X w := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change scan X (cancel t (clean w)) = atom X t * scan X w
    rw [scan_cancel,ih]

theorem scan_append (u v : Code n) :
    scan X (u ++ v) = scan X u * scan X v := by
  induction u with
  | nil => simp [scan]
  | cons a u ih => simp only [List.cons_append,scan,ih,mul_assoc]

theorem scan_back (w : Code n) : scan X (back w) = (scan X w)⁻¹ := by
  induction w with
  | nil => simp [back,scan]
  | cons a w ih =>
    change scan X (back (a::w)) = (atom X a * scan X w)⁻¹
    have f : back (a::w) = back w ++ [rev a] := by simp [back]
    rw [f,scan_append,ih,scan,atom_rev,scan,mul_one,mul_inv_rev]

theorem same_scan {u v : Code n} (h : clean u = clean v) : scan X u = scan X v := by
  rw [← scan_clean X u,← scan_clean X v,h]

/-- Stable operations on words whose value is close to the prescribed central sign. -/
structure Ledger where
  defect : Bool → ℕ → G → Prop
  base : defect false 0 1
  mono : ∀ {a b f p}, defect f a p → a ≤ b → defect f b p
  inverse : ∀ {a f p}, defect f a p → defect f a p⁻¹
  product : ∀ {a b f g p q}, defect f a p → defect g b q → defect (f ^^ g) (a+b) (p*q)
  action : ∀ (z : Code n) {a f p}, defect f a p →
    defect f (a+2*z.length) (scan X z * p * (scan X z)⁻¹)

namespace Ledger

variable {X} (B : Ledger X)
  {u v w : Code n} {a b : ℕ} {f g : Bool}

def Cell (w : Code n) (f : Bool) (a : ℕ) := B.defect f a (scan X w)

theorem refl (e : clean w = []) : B.Cell w false 0 := by
  rw [Cell,same_scan X (v := []) e,scan]
  exact B.base

theorem inv (x : B.Cell u f a) (e : clean (back u) = clean w) : B.Cell w f a := by
  rw [Cell,← same_scan X e,scan_back]
  exact B.inverse x

theorem mul (x : B.Cell u f a) (y : B.Cell v g b)
    (e : clean (u++v) = clean w) : B.Cell w (f ^^ g) (a+b) := by
  rw [Cell,← same_scan X e,scan_append]
  exact B.product x y

theorem act (z : Code n) (x : B.Cell u f a)
    (e : clean (z++u++back z) = clean w) : B.Cell w f (a+2*z.length) := by
  rw [Cell,← same_scan X e,scan_append,scan_append,scan_back]
  exact B.action z x

theorem rest (x : B.Cell u f a) (e : clean u = clean w) (h : a ≤ b) :
    B.Cell w f b := by
  rw [Cell,← same_scan X e]
  exact B.mono x h

end Ledger

/-- A central sign, kept separate from the positive generators. -/
structure Sign (j : G) : Prop where
  twice : j*j = 1
  central : ∀ x, j*x = x*j

def cap (j : G) (b : Bool) := if b then j else 1

namespace Sign
variable {j : G} (s : Sign j)
include s

theorem swap (b : Bool) (p : G) : cap j b * p = p * cap j b := by
  cases b
  · simp [cap]
  · exact s.central p

theorem sq (b : Bool) : cap j b * cap j b = 1 := by
  cases b
  · simp [cap]
  · exact s.twice

theorem join (a b : Bool) : cap j a * cap j b = cap j (a ^^ b) := by
  cases a <;> cases b <;> simp [cap,s.twice]

end Sign

/-- Exact group interpretation of the word rules. -/
def exactBook (j : G) (s : Sign j) : Ledger X where
  defect f _ x := x = cap j f
  base := rfl
  mono h _ := h
  inverse := by
    intro a f p h
    rw [h]
    exact inv_eq_of_mul_eq_one_right (s.sq f)
  product := by
    intro a b f g p q x y
    rw [x,y,s.join]
  action := by
    intro z a f p h
    rw [h,← s.swap,mul_inv_cancel_right]

open Square Crest

noncomputable section

variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {L : Fin n → U d} {R : Fin n → U k}

theorem scan_moves (hm : ∀ i, Step η Z Z (L i) (R i)) (z : Code n) :
    Moves Z η z.length (scan L z) (scan R z) := by
  induction z with
  | nil =>
    simp only [List.length_nil,scan,Moves,Nat.cast_zero,zero_mul]
    exact Step.one Z
  | cons a z ih =>
    have h : Moves Z η 1 (atom L a) (atom R a) := by
      unfold atom
      split
      · exact (moves (hm a.1)).inv
      · exact moves (hm a.1)
    rw [List.length_cons,add_comm,scan,scan]
    exact h.mul ih

theorem negative (d : ℕ) : Sign (-1 : U d) where
  twice := by rw [neg_prod,prod_neg,one_mul,neg_neg]
  central x := by rw [neg_prod,one_mul,prod_neg,mul_one]

/-- Vector interpretation. Every unchanged right factor costs two mirror errors. -/
def metricBook (hm : ∀ i, Step η Z Z (L i) (R i)) (he : 0 ≤ η) : Ledger L where
  defect f a v := Bound Z η a v (cap (-1) f)
  base := Bound.same _ _ _
  mono h m := h.weaken m he
  inverse := by
    intro a f p h
    have e := (h.symm.left p⁻¹).left (cap (-1) f)
    rw [inv_mul_cancel,mul_one,← mul_assoc,(negative d).swap f p⁻¹,
      mul_assoc,(negative d).sq,mul_one] at e
    exact e
  product := by
    intro a b f g p q x y
    rw [add_comm,← (negative d).join, (negative d).swap f]
    have e := y.left p
    rw [← (negative d).swap g p] at e
    exact e.trans (x.left _)
  action := by
    intro z a f p h
    have e := (h.left (scan L z)).right (scan_moves hm z).inv
    rw [← (negative d).swap f,mul_inv_cancel_right] at e
    exact e

theorem rescale {i j : ℕ} {p q : U d} (e : Bound Z η i p q)
    (h : i ≤ 48*j) (he : 0 ≤ η) : Bound Z ((j : ℝ)*η) 48 p q := by
  have a := e.weaken h he
  rwa [Bound,Nat.cast_mul,mul_assoc] at a

#print axioms exactBook
#print axioms metricBook
#print axioms Ledger.rest

end
end MIPStar.Connes.Fuse
