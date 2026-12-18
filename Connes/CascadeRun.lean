module

public import Connes.CascadeCombine
public import Connes.Weighted.Dyadic

@[expose] public section
/-! CASCADE §4. Each step halves the missing precision rounded down.
The same proof works on the size of a small initial projection. -/
namespace MIPStar.Connes.Cascade

open ThomGame.Analysis Crown
open Weighted (budget budget_nonneg budget_zero budget_shift budget_double budget_mul budget_sq)

variable {d n r i j : ℕ} {G : Fin 9 → UnitaryMatrix d} {q a : ℝ}
    {X Y : CMatrix d} {Z : ℕ → CMatrix d}

theorem Motion.linear (h : Motion G q X Y) (hq : 0 ≤ q) :
    Real.sqrt (cost G Y) ≤ Real.sqrt (cost G X)/2 + (2^29+2^22)*q := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [h.gain,sq_nonneg (Real.sqrt (cost G X)/2-2^29*q),sq_nonneg q,
    mul_nonneg (Real.sqrt_nonneg (cost G X)) hq]

theorem Motion.next (h : Motion G (budget (r+32) a) X Y) (ha : 0 ≤ a)
    (hi : Real.sqrt (cost G X) ≤ budget i a) (hj : 2*j ≤ i+r+1) (hu : j ≤ r) :
    Real.sqrt (cost G Y) ≤ budget j a := by
  refine Real.sqrt_le_iff.mpr ⟨budget_nonneg _ ha,h.gain.trans ?_⟩
  rw [mul_assoc,budget_sq,budget_sq]
  have k := mul_le_mul_of_nonneg_right hi (budget_nonneg (r+32) ha)
  rw [budget_mul,← pow_two] at k
  have p := mul_le_mul_of_nonneg_left k (show (0:ℝ) ≤ 2^30 by norm_num)
  apply (add_le_add p le_rfl).trans
  rw [← budget_double (j*2)]
  exact add_le_add (budget_shift (sq_nonneg _) (by omega)) (budget_shift (sq_nonneg _) (by omega))

def Follows (G : Fin 9 → UnitaryMatrix d) (q : ℝ) (Z : ℕ → CMatrix d) (n : ℕ) :=
  ∀ i < n, Motion G q (Z i) (Z (i+1))

theorem Follows.travel (h : Follows G q Z n) (hq : 0 ≤ q) :
    hsNorm (Z 0 - Z n) + 1024 * Real.sqrt (cost G (Z n)) ≤
      1024 * Real.sqrt (cost G (Z 0)) + n*((2^39+2^32+2^22)*q) := by
  induction n with
  | zero =>
    rw [sub_self,hsNorm_zero,zero_add,Nat.cast_zero,zero_mul,add_zero]
  | succ n ih =>
    have a := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    have t := h n (Nat.lt_succ_self n)
    rw [Nat.cast_succ]
    linarith only [a,triangle (Z 0) (Z n) (Z (n+1)),t.distance,t.linear hq,
      Real.sqrt_nonneg (cost G (Z n))]

theorem Follows.fast (h : Follows G (budget (r+32) a) Z n) (ha : 0 ≤ a)
    (hi : Real.sqrt (cost G (Z 0)) ≤ budget i a) (hu : i ≤ r) (hm : r < i+2^n) :
    Real.sqrt (cost G (Z n)) ≤ budget r a := by
  induction n generalizing i Z with
  | zero =>
    rw [pow_zero] at hm
    exact (show i = r by omega) ▸ hi
  | succ n ih =>
    let j := (i+r+1)/2
    have p : Real.sqrt (cost G (Z 1)) ≤ budget j a :=
      (h 0 (by omega)).next ha hi (by unfold j; omega) (by unfold j; omega)
    have k : Follows G (budget (r+32) a) (fun i => Z (i+1)) n :=
      fun l hl => h (l+1) (by omega)
    rw [pow_succ] at hm
    have hu' : j ≤ r := by unfold j; omega
    have hm' : r < j + 2^n := by unfold j; omega
    have aux := ih (i := j) (Z := fun i => Z (i+1)) k p hu' hm'
    exact aux

#print axioms Follows.travel
#print axioms Follows.fast
end MIPStar.Connes.Cascade
