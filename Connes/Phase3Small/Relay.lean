import Connes.Phase3Small.BranchResult

/-! A delivery may use an auxiliary row and column jointly.
Move a function of the primary row to the auxiliary column and
back to the other row, then apply the final rejected rectangle.
Each side can use its own local alphabet projection. -/
namespace MIPStar.Connes.Phase3Small
open Square Matrix
open Double (Slot Plan Test)
open Mux (Meter)

structure Relay (n m : ℕ) where
  p : Plan n m
  left : Slot → Square.I → Square.I
  right : Slot → Square.I → Square.I
  via : Fin n → Fin m → Slot
  row : Fin n → Fin m → Square.I → Square.I
  col : Fin n → Fin m → Square.I → Square.I

namespace Relay
variable {n m : ℕ} (s : Relay n m) (w : Mask) (c : Weft.Play n m)

def board : Test := fun u v a b =>
  decide (∃ i j : I, s.left u i = s.left u a ∧ s.right v j = s.right v b ∧
    s.p.board c u v i j = true)

def covers (x : Fin n) (y : Fin m) : Prop :=
  let u := s.p.pass x y
  let v := s.via x y
  let f := s.row x y
  let g := s.col x y
  w.usable u (s.p.y y) ∧
    (u = s.p.x x ∨ (w.usable (s.p.x x) v ∧ w.usable u v ∧
      (∀ i j, s.board c (s.p.x x) v i j = true → f i = g j) ∧
      (∀ i j, s.board c u v i j = true → f i = g j))) ∧
    ∀ a b i, f i = f a → s.board c u (s.p.y y) i b = true → c.check x y a b = true

instance (x : Fin n) (y : Fin m) : Decidable (covers s w c x y) := by
  unfold covers
  dsimp only
  infer_instance

def Valid := ∀ x, ∀ y ∈ c.choices x, s.covers w c x y

theorem validate
    (h : ∀ i, (c.choices i).all (fun j => decide (s.covers w c i j)) = true) :
    s.Valid w c := fun i j hj => of_decide_eq_true ((List.all_eq_true.mp (h i)) j hj)

noncomputable section
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {w : Mask}
    {c : Weft.Play n m} {s : Relay n m}

variable (D : Mask.Rich w (s.board c) T δ) (h : s.Valid w c)
section
include D h

end

end
end Relay
end MIPStar.Connes.Phase3Small
