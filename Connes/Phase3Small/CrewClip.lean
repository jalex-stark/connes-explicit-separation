import Connes.Phase3Small.Crew
import Connes.Phase3Small.Harbor

/-! The two restricted rows have fewer required tests. A delivery
bound on the original game applies to this smaller collection. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Weft Harbor
variable {l t d k : ℕ}

variable {G : Gates} (F : Frame G)
include F

theorem lift_le (u : Layout 51 l t) (x : Fin l) (y : Fin (31+t)) (a b : I) :
    (u.board Braid.Frame.table).check x y a b = true →
      (u.board (page G)).check x y a b = true := by
  simp only [Layout.board,Layout.check]
  cases finSumFinEquiv.symm y with
  | inr i => exact id
  | inl v =>
    by_cases e : v ∈ (page G).choices (u.origin x)
    · obtain ⟨r,g⟩ := cut_le G F _ v e
      simp only [Sum.elim_inl,e,r,if_true,g]
      exact id
    simp [e]

theorem test_le (s : Relay l (31+t)) (u : Layout 51 l t) (x y : Double.Slot) (a b : I) :
    s.board (u.board Braid.Frame.table) x y a b = true →
      s.board (u.board (page G)) x y a b = true := by
  intro z
  obtain ⟨i,j,e,f,h⟩ := of_decide_eq_true z
  refine decide_eq_true (Exists.intro i (Exists.intro j ⟨e,f,?_⟩))
  unfold Double.Plan.board at h ⊢
  cases hz : s.p.left x <;> cases ht : s.p.right y <;> simp only [hz,ht] at h ⊢
  rename_i x' y'
  cases y' with
  | inl v => exact lift_le F u x' v i j h
  | inr v => exact h

variable {w : Mask} {τ : Bool} {r : w.p.Centers}
    {s : Relay l (31+t)} {u : Layout 51 l t}
    {T : Rect d k} {δ : ℝ}
    (D : Rates (w:=w) τ r (s.board (u.board Braid.Frame.table)) T δ)

omit F in
noncomputable def reduced (F : Frame G) : Rates (w:=w) τ r (s.board (u.board (page G))) T δ where
  a := D.a
  b := D.b
  nonneg := D.nonneg
  hit := by
    intro A B _ _ _ _ x y p f g a b e
    apply D.hit _ _ p
    intro i j m n
    exact Bool.eq_false_iff.mpr fun h =>
      Bool.false_ne_true ((e _ _ m n).symm.trans (test_le F s u _ _ _ _ h))
  agrees := by
    intro x y p f g e
    exact D.agrees _ _ p f g (fun i j h => e i j (test_le F s u _ _ _ _ h))

#print axioms test_le
#print axioms reduced
end MIPStar.Connes.Phase3Small.Crew
