import Connes.Phase3Wing.HeddleRow

/-! Dilate the averaged payload measurements after summing the errors.
It suffices to know which of the original rows were copied. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Weft Phase3Weft Phase3Gap Mux
open Tradeoff.Single
open Twill (Echo)
noncomputable section
variable {a b n m l t d k : ℕ} {p : Plan a b l (m+t)} {s : Weft.Layout n l t}
  {c : Board n m} {T : Rect d k} {δ θ ε : ℝ} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid (s.board c)}
set_option maxHeartbeats 1600000
namespace Receipt
variable {u : Weft.Trial (s.board c) T ε} (h : Receipt s c u θ)
include h

theorem payload (g : s.Valid c)
    (x : Fin l ⊕ Fin t) (y : Fin m) (e : y ∈ c.choices (s.source x)) :
    (∑ a,∑ b, if c.check (s.source x) y a b then 0 else
      entry s u.P x a T ((u.Q (Fin.castAdd t y)).P b)) ≤ (5*θ)^2 := by
  cases x with
  | inr i => exact h.row_cost g i y
  | inl i =>
    simp only [Layout.source,Sum.elim_inl]
    apply le_trans _ (h.whole i y e)
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    split
    · exact le_rfl
    let z := size ((u.P i).P a*T*(u.Q (Fin.castAdd t y)).P b)
    change (z^2+z^2)/2 ≤ z^2
    linarith

theorem total (g : s.Valid c) (ht : size T = 1)
    (x : Fin n) (y : Fin m) (e : y ∈ c.choices x) :
    (∑ a,∑ b, if c.check x y a b then 0 else (balanced g u ht).corr x y a b)
      ≤ (5*θ)^2 := by
  have p := h.payload g (s.restore x) y (by rw [g.covers]; exact e)
  rw [g.covers] at p
  simp_rw [balanced_corr]
  exact p

theorem recover (g : s.Valid c) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (10*θ)) := by
  obtain ⟨D,K,_,_,Y,A,B,e,hp,hq,r⟩ := Dilate.rectangular (balanced g u ht)
  have p := h.pos
  refine ⟨D,K,Y,e,⟨⟨fun x => ⟨A x,hp x⟩,fun y => ⟨B y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hc a b mask _ good
  rw [show 10*θ/2 = 5*θ by ring]
  apply Square.restricted _ (by positivity) a b mask good
  unfold Energy.Budget
  change (∑ i,∑ j, if c.check x y i j then 0 else size (A x i*Y*B y j)^2) ≤ _
  apply le_trans _ (h.total g ht x y hc)
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · exact r x y i j

end Receipt

theorem forward (g : s.Valid c) (w : Single p s c)
    (e : Errors ((grid p (s.board c) v).pass r) (p.board (s.board c)) P Q T δ)
    (u : Echo ((grid p (s.board c) v).pass r) (p.board (s.board c)) P Q T θ)
    (z : ∀ i j, j ∈ (s.board c).choices i → covers p r i j) (h : δ ≤ θ) (ht : size T = 1) :
    ∃ (D K : ℕ) (Y : Rect D K), size Y = 1 ∧ Nonempty (Attempt c Y (10*θ)) :=
  (paid w e u z h).recover g ht

#print axioms forward
end
end MIPStar.Connes.Phase3Wing.Heddle
