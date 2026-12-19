import Connes.Fuse.Ledger

/-! The metric rules for signed words, accounting separately for
every transported generator. Word equality is still checked by Fuse. -/
namespace MIPStar.Connes.Phase3Gap.Fare
open Square Crest Fuse
noncomputable section
variable {n : ℕ} {G : Type} [Group G]

def fare (w : Fin n → ℕ) : Code n → ℕ
  | [] => 0
  | a::z => w a.1 + fare w z

structure Book (X : Fin n → G) (w : Fin n → ℕ) where
  defect : Bool → ℕ → G → Prop
  base : defect false 0 1
  mono : ∀ {a b f p}, defect f a p → a ≤ b → defect f b p
  inverse : ∀ {a f p}, defect f a p → defect f a p⁻¹
  product : ∀ {a b f g p q}, defect f a p → defect g b q → defect (f ^^ g) (a+b) (p*q)
  action : ∀ (z : Code n) {a f p}, defect f a p →
    defect f (a+2*fare w z) (scan X z * p * (scan X z)⁻¹)

namespace Book
variable {X : Fin n → G} {cost : Fin n → ℕ} (B : Book X cost)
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
    (e : clean (z++u++back z) = clean w) : B.Cell w f (a+2*fare cost z) := by
  rw [Cell,← same_scan X e,scan_append,scan_append,scan_back]
  exact B.action z x

theorem rest (x : B.Cell u f a) (e : clean u = clean w) (h : a ≤ b) :
    B.Cell w f b := by
  rw [Cell,← same_scan X e]
  exact B.mono x h
end Book

variable {d k : ℕ} {η : ℝ} {Z : Rect d k} {L : Fin n → U d} {R : Fin n → U k}
  {w : Fin n → ℕ}

theorem path (hm : ∀ i, Moves Z η (w i) (L i) (R i)) (z : Code n) :
    Moves Z η (fare w z) (scan L z) (scan R z) := by
  induction z with
  | nil =>
    simp only [fare,scan,Moves,Nat.cast_zero,zero_mul]
    exact Step.one Z
  | cons a z ih =>
    have h : Moves Z η (w a.1) (atom L a) (atom R a) := by
      unfold atom
      split
      · exact (hm a.1).inv
      · exact hm a.1
    exact h.mul ih

def weightedBook (hm : ∀ i, Moves Z η (w i) (L i) (R i)) (he : 0 ≤ η) : Book L w where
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
    have e := (h.left (scan L z)).right (path hm z).inv
    rw [← (negative d).swap f,mul_inv_cancel_right] at e
    exact e

theorem rescale (a : ℕ) : (fun i => Bound Z η (i*a)) = Bound Z (a*η) := by
  funext i
  unfold Bound
  rw [Nat.cast_mul,mul_assoc]

#print axioms weightedBook
#print axioms Book.rest
end
end MIPStar.Connes.Phase3Gap.Fare
