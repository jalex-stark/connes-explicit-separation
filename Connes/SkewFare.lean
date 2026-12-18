module

public import Connes.SkewSlide

@[expose] public section
/-! SKEW §3. For fixed j, telescope the cost using a linear
function of the central digit. The oscillation is bounded by 198. -/
namespace MIPStar.Connes.Skew
open Crown.Grid Residue

noncomputable def account (j k : F) := 11/19*(2*(j.val:ℝ)-19)*k.val

theorem spread (j k l : F) : account j k - account j l ≤ 198 := by
  unfold account
  rw [← mul_sub]
  have a : |2*(j.val:ℝ)-19| ≤ 19 := by
    rw [abs_le]
    constructor <;> linarith only [val_bound j,Nat.cast_nonneg (α:=ℝ) j.val]
  have b : |(k.val:ℝ)-l.val| ≤ 18 := by
    rw [abs_le]
    constructor <;> linarith only [val_bound k,val_bound l,Nat.cast_nonneg (α:=ℝ) k.val,
      Nat.cast_nonneg (α:=ℝ) l.val]
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<11/19)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 11/19))
    b (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem straight (j k : F) (h : j.val ≤ k.val) :
    fare j.val ≤ 61 + account j k - account j (k-j) := by
  unfold fare account
  rw [ZMod.val_sub h, Nat.cast_sub h]
  linarith only [sq_nonneg ((j.val:ℝ)-19/2)]

theorem carry (j k : F) (h : k.val < j.val) :
    fare (-j).val + 2 ≤ 62 + account j k - account j (k-j) := by
  have u := j.val_lt
  have nz : j ≠ 0 := ZMod.val_pos.mp (by omega)
  have neg : (-j).val = 19-j.val := by rw [ZMod.neg_val,ite_eq_right nz]
  have eq : (k-j).val = (-j).val + k.val := by
    rw [sub_eq_add_neg,add_comm k,ZMod.val_add_of_lt (by omega)]
  unfold fare account
  rw [eq,neg,Nat.cast_add,Nat.cast_sub (show j.val ≤ 19 by omega),Nat.cast_ofNat]
  linarith only [sq_nonneg ((j.val:ℝ)-19/2)]

#print axioms spread
#print axioms straight
#print axioms carry
end MIPStar.Connes.Skew
