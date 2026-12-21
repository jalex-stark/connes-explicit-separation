import Deprecated.Connes.Phase3Obstruction.ScaleTable

/-! Allow different triangle errors for the three ordinary laws and for
the six different orientations, using the signed reductions of RootSOS.Costs
and the decoding of RootSOS.Words. -/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open RootSOS
variable {G : Type*} [Group G] (u : Fin 6 → G) (D : Cost G) {ε : ℝ}

structure Bounds (x y z : G) (a b c : ℝ) : Prop where
  ac : D.dist (comm x z) 1 ≤ a
  bc : D.dist (comm y z) 1 ≤ b
  ab : D.dist (comm x y) z ≤ c

def Entries (ε : ℝ) := ∀ i,
  Bounds D (u i) (u (other i).1) (u (other i).2)
    ((kind i).1*ε) ((kind i).2.1*ε) ((kind i).2.2*ε)

def Prices (ε : ℝ) := ∀ i t, D.dist (ev u (law i t)) 1 ≤ C i t * ε

theorem signed {x y z : G} {r s t : ℝ} (h : Bounds D x y z r s t) :
    D.dist (comm x y⁻¹) z⁻¹ ≤ s + t ∧
    D.dist (comm x⁻¹ y) z⁻¹ ≤ r + t ∧
    D.dist (comm x⁻¹ y⁻¹) z ≤ r + s + t := by
  rcases h with ⟨a, b, c⟩
  have hi (u v : G) : D.dist (u⁻¹ * v * u) (u⁻¹ * z⁻¹ * u) = D.dist v z⁻¹ := by
    rw [D.right, D.left]
  have hu : D.dist (comm x y)⁻¹ z⁻¹ ≤ t := by rw [D.inv]; exact c
  refine ⟨?_, ?_, ?_⟩
  · rw [show comm x y⁻¹ = y⁻¹ * (comm x y)⁻¹ * y by unfold RootSOS.comm; group]
    have t := D.tri (y⁻¹ * (comm x y)⁻¹ * y) (y⁻¹ * z⁻¹ * y) z⁻¹
    rw [hi, D.comm_dist_inv] at t
    linarith
  · rw [show comm x⁻¹ y = x⁻¹ * (comm x y)⁻¹ * x by unfold RootSOS.comm; group]
    have t := D.tri (x⁻¹ * (comm x y)⁻¹ * x) (x⁻¹ * z⁻¹ * x) z⁻¹
    rw [hi, D.comm_dist_inv] at t
    linarith
  · rw [show comm x⁻¹ y⁻¹ = x⁻¹ * (y⁻¹ * comm x y * y) * x by unfold RootSOS.comm; group]
    have t := D.tri (x⁻¹ * (y⁻¹ * comm x y * y) * x) (x⁻¹ * z * x) z
    rw [D.right, D.left, D.comm_dist] at t
    have t' := D.tri (y⁻¹ * comm x y * y) (y⁻¹ * z * y) z
    rw [D.right, D.left, D.comm_dist] at t'
    linarith

theorem signedPrices (h : Entries u D ε) : Prices u D ε := by
  intro i t
  have hi := h i
  obtain ⟨p,n,b⟩ := signed D hi
  have cases : ∃ k, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = k + 5 :=
    ⟨t - 5, by omega⟩
  rcases cases with ⟨k, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
    simp only [law, C, ev_append, ev_wc, ev_single, letter_flip, letter_pos,
      Nat.cast_add, add_mul]
  · exact hi.ac
  · exact hi.bc
  · rw [D.tail]
    exact hi.ab
  · rw [D.tail_inv]
    exact p
  · rw [D.tail_inv]
    exact n
  · rw [D.tail]
    exact b

variable (hc : Prices u D ε)

include hc in
theorem insertBound (t : ℕ) : D.dist (ev u (ins t)) 1 ≤ price t * ε := by
  unfold ins
  dsimp only
  rw [ev_append, D.rotate, ← ev_append, List.take_append_drop]
  split
  · rw [ev_rev, ← inv_one (G := G), D.inv]
    exact hc _ _
  · exact hc _ _

include hc in
theorem moveBound (w : Word) (t : ℕ) :
    D.dist (ev u (move w t)) (ev u w) ≤ price t * ε := by
  unfold move
  dsimp only
  rw [ev_red, ev_append, ev_append]
  have z (p : ℕ) : ev u w = ev u (w.take p) * 1 * ev u (w.drop p) := by
    rw [mul_one, ← ev_append, List.take_append_drop]
  rw [z (t >>> 10), D.context]
  exact insertBound u D hc t

include hc in
/-- Every decoded path has error at most the cumulative charge times ε. -/
theorem walkBound (w : Word) (code n : ℕ) :
    D.dist (ev u (walk w code n)) (ev u w) ≤ (bill code n : ℝ) * ε := by
  induction n generalizing code with
  | zero => simp [walk, D.refl, bill]
  | succ n ih =>
    rw [walk, bill, Nat.cast_add, add_mul]
    exact (D.tri _ _ _).trans
      (add_le_add (moveBound u D hc _ _) (ih (code >>> 13)))

#print axioms signedPrices
#print axioms walkBound
end MIPStar.Connes.Phase3Obstruction.Scale
