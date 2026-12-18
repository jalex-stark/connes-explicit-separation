module

public import Connes.Weft.Layout
public import Connes.Weft.Zero

@[expose] public section
/-! The transferred questions have exactly the old four-outcome row measurements.
Bob asks only for the two shared signs of each added row. -/
namespace MIPStar.Connes.Weft
open Square
open Win hiding K size
noncomputable section

variable {n m l t : ℕ} {s : Layout n l t} {c : Board n m}
  {G : Type} [Group G] {j : G} {z : Fin m → K → G} {v : Fin n → I → G}

theorem common {x y : Fin n} {f : Face l} (e : f.Match c x y) (h : c.Fits j z v) (p : K) :
    v y (ends f.axis p).1 * (v y (ends f.axis p).2)⁻¹ =
      v x (ends f.axis p).1 * (v x (ends f.axis p).2)⁻¹ := by
  obtain ⟨a,b⟩ := e.2 p
  obtain ⟨⟨w,k⟩,u⟩ := Option.isSome_iff_exists.mp a
  have i := h x f.axis p
  have r := h y f.axis p
  rw [u] at i
  rw [← b,u] at r
  exact Eq.trans r (Eq.symm i)

attribute [local irreducible] effect in
theorem chosen (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (h : c.Fits j z v)
    {x : Fin l} {y : Fin n} {f : Face l} (p : c.row y = none)
    (e : f.Match c y (s.origin f.index)) {a b : I} (w : f.test x a b = false) :
    (Sync.both c z v j hj).corr (.inl (s.origin x)) (.inl y) a b = 0 := by
  simp only [Face.test,decide_eq_false_iff_not,not_forall] at w
  obtain ⟨rfl,w⟩ := w
  have u := no_overlap hc _ _ _ _ _ w (common e h)
  simp only [CoStrategy.corr,Sync.both,Trit.potential,Trit.scale,Trit.view,e.1,p,
    Option.getD_none,rowPot,ite_true,u,inner_zero_right,Complex.zero_re]

def addressOf (s : Layout n l t) :
    Fin (m+t) → Sync.Q n m := fun y =>
  Sum.elim Sum.inr (fun i => Sum.inl (s.moved i).old) (finSumFinEquiv.symm y)

theorem effective {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : CoStrategy (Sync.Q n m) (Sync.Q n m) I I E)
    (x : Fin l) (y : Fin (m+t)) (a b : I) :
    (Sync.pull A (Sum.inl ∘ s.origin) (addressOf s)).corr x y a b =
      A.corr (.inl (s.origin x)) (addressOf s y) a b := rfl

attribute [local irreducible] effect Sync.both in
theorem play_perfect (g : s.Valid c)
    (hj : j ≠ 1) (hj₂ : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (u : ∀ y r, c.col y = some r → ∀ p, z y p = 1) (h : c.Fits j z v) :
    Perfect (s.board c) := by
  refine ⟨_,_,_,_,Sync.pull (Sync.both c z v j hj) (Sum.inl ∘ s.origin) (addressOf s),?_⟩
  intro x y a b e
  rw [effective]
  simp only [Layout.board,Layout.check] at e
  rw [addressOf]
  cases r : finSumFinEquiv.symm y with
  | inl q =>
    simp only [r,Sum.elim_inl] at e
    split at e
    · exact Sync.bad4 hj hj₂ hc u h (.inl (s.origin x)) (.inr q) a b e
    · contradiction
  | inr i =>
    simp only [r,Sum.elim_inr,MyRow.test,Bool.and_eq_false_iff] at e
    obtain ⟨v,_,f,l,_⟩ := g.rows i
    rcases e with w|w
    · exact chosen (s := s) hj hc h v f w
    · exact chosen (s := s) hj hc h v l w

#print axioms play_perfect

end
end MIPStar.Connes.Weft
