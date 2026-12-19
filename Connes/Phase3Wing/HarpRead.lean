import Connes.Phase3Wing.HarpFit

/-! At the sole exceptional matching the extra vertex sign changes
the comparison from magic row 1 to magic row 2. -/
namespace MIPStar.Connes.Phase3Wing.Harp
open Square Trit Wire
open Win hiding K size
noncomputable section

variable {G : Type} [Group G] {l : G} {z : Fin 32 → K → G} {v : Fin 53 → I → G}

private theorem sign_check : ∀ a b,
    split 1 a ≠ send table (2,1) b →
      (sign a 1 ^^ decide (side (some 1) b = 0)) ≠ sign b 1 := by decide

attribute [local irreducible] effect in
theorem exceptional (h2 : l*l = 1) (hc : ∀ g : G, l*g = g*l)
    (u : ∀ y i, table.col y = some i → ∀ q, z y q = 1) (h : table.Fits l z v)
    (a b : I) (f : split 1 a ≠ send table (2,1) b) :
    effect .L (v 18) (Win.size 1) (Win.alice 1 a) (right table v (2,1) b (state l)) = 0 := by
  let p := side (some 1) b
  change effect .L (v 18) (Win.size 1) (Win.alice 1 a)
    (effect .R (boxPot 1 (edgeValue table v 2 1)) 2 (edgeVec 1 p b) (state l)) = 0
  apply edge_zero h2 hc _ _ _ _ _ _ _ (decide (p = 0))
  · have e : table.row 2 = some 2 := rfl
    have w : ∀ q, table.slot 18 1 q = some (1,decide (q = 0)) := by decide
    have t := h 18 1 p
    rw [w] at t
    rw [frame_value e]
    simp only [Board.SlotOK,u 1 1 rfl p] at t
    exact t
  · exact gate_signs 1 p a b _ (sign_check a b f)

attribute [local irreducible] effect in
theorem regular (u : ∀ y i, table.col y = some i → ∀ q, z y q = 1) (h : table.Fits l z v)
    (x : Fin 53) (j : J) (e : live table x j = true) (ne : (x,j) ≠ (18,1)) (b : I) :
    send table (plan.rep (plan.addr x j)) b = send table (x,j) b ∧
    right table v (plan.rep (plan.addr x j)) b = right table v (x,j) b := by
  have ta := List.all_eq_true.mp (List.all_eq_true.mp alternate x (by simp)) j (by simp)
  simp only [e,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ta
  rcases ta with g | ⟨rfl,rfl⟩
  · obtain ⟨t,a,k⟩ := address_value u h g
    constructor
    · simp only [send,t,a]
    · rw [t] at k
      simp only [right,k,t]
  · exact (ne rfl).elim

#print axioms exceptional
#print axioms regular
end
end MIPStar.Connes.Phase3Wing.Harp
