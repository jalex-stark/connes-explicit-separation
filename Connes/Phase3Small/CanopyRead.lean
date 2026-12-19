import Connes.Phase3Small.CanopyRaw
import Connes.Phase3Small.CanopyRoute

namespace MIPStar.Connes.Phase3Small.Canopy
open Square Matrix Finset Weft Phase3Weft
open Harbor (Rates alice bob)
open Fern (Seed)
noncomputable section
variable {n m l t h k : ℕ} {w : Mask} {τ : Bool} {r : w.p.Centers}
  {s : Relay l (m+t)} {u : Layout n l t} {c : Board n m}
  {T : Rect h k} {δ : ℝ} {d : Design l m t} {Z : Fin t → Seed m t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board c)) T δ)
  (drives : Drives D L) (ready : Ready (w:=w) τ r s u c d Z L)
  (valid : u.Valid c)

include drives ready valid
set_option maxHeartbeats 1800000 in
theorem price_axis (x : Fin l ⊕ Fin t) (witness : u.restore (u.source x) = x)
    (y : Fin m) (v : y ∈ c.choices (u.source x)) (e : Edge (w:=w) τ r s u c d Z L x y) :
    (∑ a, ∑ b, if c.check (u.source x) y a b then 0 else
      entry u (seen D d) x a T (box D d y b)) ≤ ((L:ℝ)*δ)^2 := by
  have h : (580000*δ)^2 ≤ ((L:ℝ)*δ)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) D.nonneg)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast ready.1) D.nonneg) 2
  by_cases inv : d.inverted y = true
  · simp only [Edge,box,inv,if_true] at e ⊢
    rcases e with ⟨rfl,e⟩|⟨hV,p⟩
    · obtain ⟨p,a⟩ := ready.2.2.2.2.1 y inv
      have b := Bloom.basic D a (seen D d)
        (by simp only [seen,ready.2.1 (d.invert y).witness witness]) _ e
      rw [p] at b
      exact b.trans h
    · rw [Bloom.unchanged _ _ hV _ _ _ _]
      exact raw D drives ready valid x witness _ v p
  cases eq : d.special y with
  | none =>
    simp only [Edge,box,if_neg inv,eq] at e ⊢
    exact raw D drives ready valid x witness _ v e
  | some z =>
    simp only [Edge,box,if_neg inv,eq] at e ⊢
    rcases e with ⟨t,g⟩|⟨t,g⟩
    · exact (driven D ready valid z _ witness _ t g).trans h
    · rw [Sprig.unchanged _ _ t _ _ _ _]
      rcases g with ⟨g,p⟩|g
      · rw [g]
        exact raw D drives ready valid x witness _ v p
      · cases x with
        | inr i => exact False.elim g
        | inl q =>
          exact (Sprig.direct D q _ g (seen D d) (by simp only [seen,ready.2.1 q witness])).trans
            (le_trans (by linarith only [sq_nonneg δ]) h)

theorem restore_axis (ht : size T = 1) :
    ∃ (D' K : ℕ) (Y : Rect D' K), size Y = 1 ∧ Nonempty (Attempt c Y (2*(L:ℝ)*δ)) := by
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (game D d valid ht)
  have pos := D.nonneg
  refine ⟨d',k',Y,e,⟨⟨fun x => ⟨P x,hp x⟩,fun y => ⟨Q y,hq y⟩,by positivity,?_⟩⟩⟩
  intro x y hxy a b mask _ good
  rw [show 2*(L:ℝ)*δ/2 = (L:ℝ)*δ by ring]
  apply Square.restricted _ (by positivity) a b mask good
  have g : Edge (w:=w) τ r s u c d Z L (u.restore x) y :=
    of_decide_eq_true (List.all_eq_true.mp (ready.2.2.2.2.2 x) y hxy)
  have z := price_axis D drives ready valid (u.restore x) (by rw [valid.covers]) y
    (by rw [valid.covers]; exact hxy) g
  rw [valid.covers] at z
  apply le_trans _ z
  refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_)
  split
  · rfl
  · exact (hr x y i v).trans (corr D d valid ht x y i v)

#print axioms price_axis
#print axioms restore_axis
end
end MIPStar.Connes.Phase3Small.Canopy
