import Connes.GapFormal.HashQuadratic

/-! Dinur/paper/costshort.tex eq:merged. Fix a fine block and
average the two collision indicators with its common value. Retain
the negative square of all other blocks until the final inequality. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable (m : Masks F) (v : F → ι → ℂ) (x : F)

omit [Fintype F] in
/-- Every readout agrees with itself (eq:merged). -/
lemma self (k : FunctionSet F) : hit k x x = 1 := if_pos rfl

omit [Fintype F] in
/-- Squaring a collision indicator leaves it unchanged (eq:merged). -/
lemma square (k : FunctionSet F) (y : F) : hit k x y * hit k x y = hit k x y := by
  unfold hit; split <;> norm_num

/-- Pairing against zero on the right vanishes (eq:merged). -/
lemma iz (a : ι → ℂ) : ip a 0 = 0 := by simp [ip]
/-- Pairing against zero on the left vanishes (eq:merged). -/
lemma zi (a : ι → ℂ) : ip 0 a = 0 := by rw [ip_sym,iz]

/-- Remove one selected vector from its indexed family (eq:merged). -/
def other (y : F) := if y = x then 0 else v y
/-- Retain only the selected vector of a family (eq:merged). -/
def main (y : F) := if y = x then v y else 0

/-- Average two collision indicators on the nonselected components (eq:merged). -/
lemma cross (y z : F) :
    m.random.E (fun k => hit k x y*hit k x z)*ip (v y) (v z) =
      (1-chi)^2*ip (main v x y) (main v x z) + chi*ip (v y) (v z) +
        chi*(1-chi)*(if z = y then N₂ (v y) else 0) -
        chi*(1-chi)*ip (other v x y) (other v x z) := by
  by_cases h : y = x
  · subst y
    by_cases e : z = x
    · subst z
      simp only [self,one_mul,Draw.const,main,other,if_true,ip]
      simp only [star_zero,zero_dotProduct,Complex.zero_re,BridgeJoin.sq]
      ring
    simp only [self,one_mul,m.mean e,main,other,if_true,if_neg e,iz,zi]
    ring
  by_cases e : z = x
  · subst z
    simp only [self,mul_one,m.mean h,main,other,if_true,if_neg h,if_neg (Ne.symm h),iz,zi]
    ring
  by_cases r : z = y
  · subst z
    simp only [square,m.mean h,main,other,if_neg h,if_true,zi]
    rw [ip_self (v y)]
    ring
  simp only [m.both h e r,main,other,if_neg h,if_neg e,if_neg r,zi]
  ring

/-- Sum the vectors whose readout agrees with a distinguished input (eq:merged). -/
def block (k : FunctionSet F) := ∑ y, hit k x y • v y

/-- Exact second moment of a block singled out by its compressed label (eq:merged). -/
theorem first_exact :
    m.random.E (fun k => N₂ (block v x k)) =
    (1-chi)^2*N₂ (v x)+chi*N₂ (∑ y, v y) + chi*(1-chi)*(∑ y, N₂ (v y)) -
      chi*(1-chi)*N₂ (∑ y, other v x y) := by
  have h : ∑ y, main v x y = v x := by simp [main]
  have e (k : FunctionSet F) : N₂ (block v x k) =
      ∑ y, ∑ z, (hit k x y*hit k x z)*ip (v y) (v z) := by
    simp only [block,sum_sq,ip_smul_l,ip_smul_r,mul_assoc,mul_left_comm]
  simp only [e,Draw.sum,Draw.scale',cross,sum_sub_distrib,sum_add_distrib,
    ← Finset.mul_sum,← sum_sq,h,sum_ite_eq',mem_univ,if_true]

/-- Bound that moment using the individual energies and the total vector (eq:merged). -/
theorem first :
    m.random.E (fun k => N₂ (block v x k)) ≤
    (1-chi)^2*N₂ (v x)+chi*N₂ (∑ y, v y) + chi*(1-chi)*(∑ y, N₂ (v y)) := by
  rw [first_exact]
  exact sub_le_self _ (mul_nonneg (by norm_num [chi]) (sq_nonnegative _))

#print axioms cross
#print axioms first
end Leakage
end MIPStar.GapFormal.ScalePrice
