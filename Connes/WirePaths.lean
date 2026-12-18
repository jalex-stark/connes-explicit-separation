module

public import Connes.WirePlay

@[expose] public section
/-! WIRE §3. A losing event is a path of three binary projections.
In each of four components at least one requested sign is wrong. -/
namespace MIPStar.Connes.Wire

open Square Matrix Trit
noncomputable section
variable {d k n m w : ℕ} {δ : ℝ} {T : Rect d k} {c : Board n m} {s : Plan n w}

theorem skip {η : ℝ} {X : Rect d k} {P : M k} (h : size (X*(1-P)) ≤ η) :
    Square.Close η (X*P) X := by
  apply Square.Close.symm
  rw [Matrix.mul_sub,Matrix.mul_one] at h
  exact h

theorem at_zero {η : ℝ} {X : Rect d k} (h : size X ≤ η) : Square.Close η X 0 := by
  rw [Square.Close,sub_zero]
  exact h

theorem of_zero {η : ℝ} {X : Rect d k} (h : Square.Close η X 0) : size X ≤ η := by
  rwa [Square.Close,sub_zero] at h

theorem shrink {X : Rect d k} {P : M k} (h : size X ≤ δ) (e : IsStarProjection P) :
    size (X*P) ≤ δ := by
  have a := (at_zero h).rproj e
  rw [Matrix.zero_mul] at a
  exact of_zero a

theorem one_fails {X : Rect d k} {P Q R : M k}
    (u : IsStarProjection Q) (v : IsStarProjection R)
    (h : size (X*P) ≤ δ ∨ (Square.Close δ (X*P) X ∧
      (size (X*Q) ≤ δ ∨ (Square.Close δ (X*Q) X ∧ size (X*R) ≤ δ)))) (p : 0 ≤ δ) :
    size (X*P*Q*R) ≤ 3*δ := by
  rcases h with h | ⟨h,t⟩
  · exact (shrink (shrink h u) v).trans (by linarith)
  have a := ((h.rproj u).rproj v).bound
  rcases t with t | ⟨t,e⟩
  · exact a.trans ((add_le_add (shrink t v) le_rfl).trans (by linarith))
  apply a.trans
  linarith only [e,(t.rproj v).bound]

/-- The two distinct matching signs distinguish all four old outcomes. -/
theorem distinguish : ∀ i j, i ≠ j → ∀ a b, split i a = split i b →
    split j a = split j b → a = b := by decide

theorem different : ∀ (k h : J), k ≠ h → ∀ p i,
    split h (label k p i) =
      (if i = 0 then split h (label k p 0) else opp (split h (label k p 0))) := by decide

def usable (c : Board n m) : Bool :=
  (List.finRange n).all fun x => (List.finRange 3).any fun j =>
    (key c x != j) && live c x j

theorem second (e : usable c = true) (x : Fin n) : ∃ j, key c x ≠ j ∧ live c x j = true := by
  simpa using (List.all_eq_true.mp e x (by simp))

namespace Play
variable (t : Play c s T δ)

theorem stays (x : Fin n) (p i : K) {j : J} (e : live c x j = true) (r : K)
    (a : split j (label (key c x) p i) = r) :
    Square.Close δ (t.F x p i*T*t.W x j r) (t.F x p i*T) := by
  have q := t.row_test x p i e (opp r) (by rw [a]; exact (diff _).symm)
  rw [W,reply,pick_other] at q
  exact skip q

theorem reject (x : Fin n) {h j : J} (u : key c x ≠ h) (v : live c x h = true)
    (e : live c x j = true) (a : I) (r : K) (g : split j a ≠ r) (p i : K) :
    size (t.F x p i*T*t.W x j r*t.W x (key c x) (split (key c x) a)*
      t.W x h (split h a)) ≤ 3*δ := by
  apply one_fails (t.proj _ _ _) (t.proj _ _ _) _ t.nonneg
  by_cases d : split j (label (key c x) p i) = r
  · right
    refine ⟨t.stays _ _ _ e r d,?_⟩
    by_cases l : split (key c x) (label (key c x) p i) = split (key c x) a
    · right
      refine ⟨t.stays _ _ _ (key_live c x) _ l,t.row_test _ _ _ v _ ?_⟩
      intro z
      have b := distinguish _ _ u _ _ l z
      rw [b] at d
      exact g d
    · exact .inl (t.row_test _ _ _ (key_live c x) _ l)
  · exact .inl (t.row_test _ _ _ e _ d)

#print axioms reject

end Play
end
end MIPStar.Connes.Wire
