import Deprecated.Connes.Phase3Small.Birch
import Deprecated.Connes.Phase3Small.Harbor
import Deprecated.Connes.Phase3Small.TiltRead
import Deprecated.Connes.Phase3Small.FeatherRead
import Deprecated.Connes.Phase3Small.Fletch

/-! The two restricted rows have fewer required tests. A delivery
bound on the original game applies to this smaller collection. -/
namespace MIPStar.Connes.Phase3Small.Birch
open Square Weft Harbor
variable {l t d k : ℕ}

theorem cut_le (x : Fin 51) (y : Fin 31) (h : y ∈ page.choices x) :
    y ∈ Braid.Frame.table.choices x ∧
      ∀ a b, page.check x y a b = Braid.Frame.table.check x y a b := by
  by_cases c : trimmed x = true
  · have e : x = 43 ∨ x = 34 := by simpa [trimmed] using c
    have t : ∀ i : Fin 51, i = 43 ∨ i = 34 → ∀ j ∈ page.choices i,
        j ∈ Braid.Frame.table.choices i ∧
          ∀ a b, page.check i j a b = Braid.Frame.table.check i j a b := by decide +kernel
    exact t _ e _ h
  have f : trimmed x = false := Bool.eq_false_iff.mpr c
  constructor
  · simpa [page,Board.choices,Board.boxes,Board.one,f] using h
  · intro a b
    simp [page,Board.check,f]

theorem lift_le (u : Layout 51 l t) (x : Fin l) (y : Fin (31+t)) (a b : I) :
    (u.board Braid.Frame.table).check x y a b = true →
      (u.board page).check x y a b = true := by
  simp only [Layout.board,Layout.check]
  cases finSumFinEquiv.symm y with
  | inr i => exact id
  | inl v =>
    by_cases e : v ∈ page.choices (u.origin x)
    · obtain ⟨r,g⟩ := cut_le _ v e
      simp only [Sum.elim_inl,e,r,if_true,g]
      exact id
    simp [e]

theorem test_le (s : Relay l (31+t)) (u : Layout 51 l t) (x y : Double.Slot) (a b : I) :
    s.board (u.board Braid.Frame.table) x y a b = true →
      s.board (u.board page) x y a b = true := by
  intro z
  obtain ⟨i,j,e,f,h⟩ := of_decide_eq_true z
  refine decide_eq_true (Exists.intro i (Exists.intro j ⟨e,f,?_⟩))
  unfold Double.Plan.board at h ⊢
  cases hz : s.p.left x <;> cases ht : s.p.right y <;> simp only [hz,ht] at h ⊢
  rename_i x' y'
  cases y' with
  | inl v => exact lift_le u x' v i j h
  | inr v => exact h

variable {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (31+t)} {u : Layout 51 l t}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board Braid.Frame.table)) T δ)

noncomputable def reduced : Rates (w:=w) τ r (s.board (u.board page)) T δ where
  a := D.a
  b := D.b
  nonneg := D.nonneg
  hit := by
    intro A B _ _ _ _ x y p f g a b e
    apply D.hit _ _ p
    intro i j m n
    exact Bool.eq_false_iff.mpr fun h =>
      Bool.false_ne_true ((e _ _ m n).symm.trans (test_le s u _ _ _ _ h))
  agrees := by
    intro x y p f g e
    exact D.agrees _ _ p f g (fun i j h => e i j (test_le s u _ _ _ _ h))

end MIPStar.Connes.Phase3Small.Birch
