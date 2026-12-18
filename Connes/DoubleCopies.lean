module

public import Connes.DoublePlacement
public import Connes.Weft.Exact

@[expose] public section
/-! DOUBLE §6. The regular representation answering an old row also
provides its mirror. The new column is on the same Hilbert space. -/
namespace MIPStar.Connes.Double
open Square Weft
open Win hiding K size
noncomputable section
variable {n m l t : ℕ}

def Good (c : Play n m) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (S : CoStrategy (Fin n) (Fin m ⊕ Fin n) I I E),
    ∀ x y a b, Plan.verify c x y a b = false → S.corr x y a b = 0

variable {s : Layout n l t} {c : Board n m}
  {G : Type} [Group G] {j : G} {z : Fin m → K → G} {v : Fin n → I → G}

attribute [local irreducible] effect Sync.both in
theorem transfer (g : s.Valid c)
    (hj : j ≠ 1) (hj₂ : j*j = 1) (hc : ∀ g : G, j*g = g*j)
    (u : ∀ y r, c.col y = some r → ∀ p, z y p = 1) (h : c.Fits j z v) :
    Good (s.board c) := by
  let T := Sync.both c z v j hj
  let X : Fin l → Sync.Q n m := Sum.inl ∘ s.origin
  refine ⟨_,_,_,_,Sync.pull T X (Sum.elim (addressOf s) X),?_⟩
  rintro x (y|i) a b e
  · change T.corr (.inl (s.origin x)) (addressOf s y) a b = 0
    simp only [Plan.verify,Sum.elim_inl,Layout.board,Layout.check] at e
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
  · simp only [Plan.verify,Sum.elim_inr,decide_eq_false_iff_not,not_forall] at e
    obtain ⟨rfl,w⟩ := e
    exact Sync.diag_corr T (Sync.copies c z v hj hc) (X x) w

#print axioms transfer
end
end MIPStar.Connes.Double
