import Connes.GapFormal.FlowStart

/-! costreuse.tex eq:returncost. The two reserve functions share
one Lipschitz budget and one pointwise square. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage


namespace Flow
open Fee Bill
open scoped Matrix.Norms.L2Operator

open Penalty
variable {x y r : ℝ}


/-- Taking positive parts is monotone and contracts ordered differences (eq:returncost). -/
lemma max_gap (a : y ≤ x) :
    0 ≤ max x 0 - max y 0 ∧ max x 0 - max y 0 ≤ x-y := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_right _ a)
  rcases le_total 0 y with h|h
  · rw [max_eq_left h,max_eq_left (h.trans a)]
  · rw [max_eq_right h,sub_zero]
    exact max_le (by linarith) (sub_nonneg.mpr a)

/-- The second penalty has slope bounded by the expansion factor (eq:returncost). -/
lemma second_gap (a : x ≤ y) :
    0 ≤ second y-second x ∧ second y-second x ≤ stretch*(y-x) := by
  obtain ⟨h,k⟩ := max_gap (sub_le_sub_left a β)
  have g := max_gap (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_nonneg.mp h) stretch_pos.le) β)
  exact ⟨g.1,g.2.trans (by linarith only [mul_le_mul_of_nonneg_left k stretch_pos.le])⟩

/-- Share the squared difference between both penalties for ordered inputs (eq:returncost). -/
lemma ordered_gap (a : x ≤ y) :
    (first x-first y)^2+decay*(second x-second y)^2 ≤ (x-y)^2 := by
  have l : 0 ≤ first x-first y := (max_gap (sub_le_sub_left a 1)).1
  obtain ⟨r,s⟩ := second_gap a
  have e : first x-first y+(second y-second x)/stretch ≤ y-x := by
    rcases le_or_gt 1 x with h|h
    · rw [first,first,max_eq_right (sub_nonpos.mpr h),
        max_eq_right (sub_nonpos.mpr (h.trans a)),sub_self,zero_add,div_le_iff₀ stretch_pos]
      rwa [mul_comm]
    · rw [second_zero h.le,sub_zero,first,max_eq_left (sub_nonneg.mpr h.le)]
      rcases le_total y 1 with g|g
      · rw [second_zero g,first,max_eq_left (sub_nonneg.mpr g),zero_div]
        linarith
      · have q := (second_gap g).2
        rw [second_zero le_rfl,sub_zero,mul_comm] at q
        rw [first,max_eq_right (sub_nonpos.mpr g)]
        linarith only [(div_le_iff₀ stretch_pos).mpr q]
  have m := div_nonneg r stretch_pos.le
  have z := pow_le_pow_left₀ (add_nonneg l m) e 2
  have t : (first x-first y)^2+((second y-second x)/stretch)^2 ≤ (y-x)^2 :=
    by linarith only [z,mul_nonneg l m]
  rw [div_pow,div_eq_mul_one_div] at t
  rw [decay]
  linarith only [t]

/-- The two penalties satisfy a joint Lipschitz bound in either order (eq:returncost). -/
theorem paired_lip (x y : ℝ) :
    (first x-first y)^2+decay*(second x-second y)^2 ≤ (x-y)^2 := by
  rcases le_total x y with h|h
  · exact ordered_gap h
  · linarith only [ordered_gap h]

#print axioms paired_lip
end Flow
end Grove
end MIPStar.GapFormal.ScalePrice
