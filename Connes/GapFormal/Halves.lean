import Connes.GapFormal.Prompts
import Connes.GapFormal.Hybrid

/-! Dinur/paper/hybrid.tex. A hybrid prompt reads Z on the first half
and X on the second half of the first register. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix
set_option maxHeartbeats 1000000

variable {m : ℕ}

/-- Keep one of the two disjoint coordinate sets (sec:usesquare). -/
def cut (m : ℕ) (b : Bool) : Bits (m+m) →+ Bits (m+m) where
  toFun x i := if decide (i.val < m) = b then x i else 0
  map_zero' := by ext; simp
  map_add' x y := by ext i; simp; split_ifs <;> simp

/-- A coordinate mask survives precisely on its selected half (sec:usesquare). -/
lemma cut_point (i : Fin (m+m)) (b : Bool) :
    cut m b (Pi.single i 1) = if decide (i.val < m) = b then Pi.single i 1 else 0 := by
  funext j
  by_cases he : j = i
  · subst j
    simp only [cut,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
    split_ifs <;> rfl
  · split_ifs <;> simp [cut,Pi.single_eq_of_ne he]

/-- Masks supported on opposite halves pair trivially (sec:usesquare). -/
lemma cut_disjoint (x y : Bits (m+m)) : (dot (m+m)).bit (cut m true x) (cut m false y) =
    false := by
  have h : cut m true x ⬝ᵥ cut m false y = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i.val < m <;> simp [cut,hi]
  change bit (_ ⬝ᵥ _) = _
  rw [h]; rfl

/-- The entire hybrid register fits in one string. The other entry is constant and may be ignored
(sec:usesquare). -/
def hybrid (m : ℕ) : Prompt (m+m) (Pair (m+m)) :=
  prompt ((oneReg _).comp (cut m true)) ((oneReg _).comp (cut m false)) 0 0
    (by
      intro u v
      change ((dot _).bit (cut m true u) (cut m false v) ^^ (dot _).bit 0 0) = _
      rw [cut_disjoint,(dot _).zero_left]; rfl)
    (fun _ _ => (pairing _).zero_left _)
    (fun _ _ => ((pairing _).zero_left _).trans ((pairing _).zero_right _).symm)

/-- On the first half the hybrid agrees with the first action of the first column
(sec:usesquare). -/
lemma hybrid_first (i : Fin m) :
    (hybrid m).a.M (Pi.single (Fin.castAdd m i) 1) =
      (west (m+m)).a.M (Pi.single (Fin.castAdd m i) 1) := by
  let z : Bits (m+m) := Pi.single (Fin.castAdd m i) 1
  change weyl (cut m true z,0) (cut m false z,0) = weyl (z,0) 0
  have hi : (Fin.castAdd m i).val < m := i.isLt
  simp only [z,cut_point,decide_eq_true hi,if_true,Bool.true_eq_false,if_false]
  rfl

/-- On the last half the hybrid agrees with the second action of the middle row (sec:usesquare). -/
lemma hybrid_last (i : Fin m) :
    (hybrid m).a.M (Pi.single (Fin.natAdd m i) 1) =
      (middle (m+m)).b.M (Pi.single (Fin.natAdd m i) 1) := by
  let z : Bits (m+m) := Pi.single (Fin.natAdd m i) 1
  change weyl (cut m true z,0) (cut m false z,0) = weyl 0 (z,0)
  have hi : ¬(Fin.natAdd m i).val < m := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [z,cut_point,decide_eq_false hi,if_true,Bool.false_eq_true,if_false]
  rfl

#print axioms hybrid
#print axioms hybrid_first
#print axioms hybrid_last
end MIPStar.GapFormal.Square
