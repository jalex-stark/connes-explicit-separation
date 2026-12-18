module

public import Connes.Win.Statement

@[expose] public section
/-! The four real columns of each measurement in SQUARES.md §2, before
applying the group-valued potentials. Integer normalization avoids square roots.
The finite sign identities are verified by kernel reduction. -/
namespace MIPStar.Connes.Win

/-- The integer represented by a sign bit. -/
def pm (f : Bool) : ℤ := if f then -1 else 1

/-- Alice's signed column. Row zero is the Gray coordinate basis. Row one
and all gates use a Hadamard matrix. Row two also negates coordinate 2. -/
def alice (r : Fin 3) (a i : Fin 4) : ℤ :=
  if r = 0 then if gray a = i then 1 else 0
  else if i = 0 then 1
  else if i = 1 then pm (sign a 0)
  else if i = 2 then pm (sign a 2 ^^ decide (r = 2))
  else pm (sign a 1)

/-- Squared norm of Alice's column. -/
def size (r : Fin 3) : ℤ := if r = 0 then 1 else 4

/-- Bob's signed column supported at the two endpoints of the chosen side. -/
def edgeVec (m : Fin 3) (p : Fin 2) (b i : Fin 4) : ℤ :=
  if i = (ends m p).1 then 1 else if i = (ends m p).2 then pm (sign b 1) else 0

/-- The measurement of a column or a box with the required selector convention. -/
def bob (c : Option (Fin 3)) (m : Fin 3) (b i : Fin 4) : ℤ :=
  edgeVec m (side c b) b i

/-- The explicit four-term expansion of an entry in the row Gram matrix. -/
def gram (f : Fin 4 → Fin 4 → ℤ) (i j : Fin 4) : ℤ :=
  f 0 i * f 0 j + f 1 i * f 1 j + f 2 i * f 2 j + f 3 i * f 3 j

/-- The row Gram matrix is a positive multiple of the identity. -/
structure Complete (f : Fin 4 → Fin 4 → ℤ) (n : ℤ) : Prop where
  pos : 0 < n
  rows : ∀ i j, gram f i j = if i = j then n else 0

theorem alice_complete (r : Fin 3) : Complete (alice r) (size r) := by
  constructor
  · unfold size
    split <;> decide
  · exact (by decide : ∀ r i j, gram (alice r) i j = if i = j then size r else 0) r

theorem bob_complete (c : Option (Fin 3)) (m : Fin 3) : Complete (bob c m) 2 := by
  refine ⟨by decide,?_⟩
  have h0 : ∀ m i j, gram (bob none m) i j = if i = j then 2 else 0 := by decide
  have h1 : ∀ m i j, gram (bob (some 1) m) i j = if i = j then 2 else 0 := by decide
  by_cases hc : c = some 1
  · exact hc.symm ▸ h1 m
  · have h : bob c m = bob none m := by
      funext b i
      simp [bob,side,hc]
    rw [h]
    exact h0 m

theorem ends_ne : ∀ m p, (ends m p).1 ≠ (ends m p).2 := by decide

theorem edge_left (m : Fin 3) (p : Fin 2) (b : Fin 4) :
    edgeVec m p b (ends m p).1 = 1 := by rw [edgeVec,ite_eq_left rfl]

theorem edge_right (m : Fin 3) (p : Fin 2) (b : Fin 4) :
    edgeVec m p b (ends m p).2 = pm (sign b 1) := by
  rw [edgeVec,ite_eq_right (ends_ne m p).symm,ite_eq_left rfl]

theorem edge_off (m : Fin 3) (p : Fin 2) (b i : Fin 4) (h : i ≠ (ends m p).1)
    (k : i ≠ (ends m p).2) : edgeVec m p b i = 0 := by
  rw [edgeVec,ite_eq_right h,ite_eq_right k]

/-- All nine magic-square tests are identities of two real entries. -/
theorem magic_signs : ∀ r m a b, sign a m ≠ colsign b m r →
    alice r a (ends m (side (some m) b)).1 +
      pm (sign b 1) * alice r a (ends m (side (some m) b)).2 = 0 := by
  decide

/-- On each edge of a gate the Hadamard character has the prescribed parity. -/
theorem gate_signs : ∀ m p a b f, (sign a m ^^ f) ≠ sign b 1 →
    alice 1 a (ends m p).1 + pm f * (pm (sign b 1) * alice 1 a (ends m p).2) = 0 := by
  decide

#print axioms alice_complete
#print axioms bob_complete
#print axioms magic_signs
#print axioms gate_signs

end MIPStar.Connes.Win
