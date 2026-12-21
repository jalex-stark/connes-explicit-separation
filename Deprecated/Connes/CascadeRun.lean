import Connes.CascadeRun
import Deprecated.Connes.CascadeCombine
import Deprecated.Connes.Weighted.Dyadic

/-! Declarations formerly in `Connes.CascadeRun` that no main theorem uses. -/

/-! CASCADE §4. Each step halves the missing precision rounded down.
The same proof works on the size of a small initial projection. -/
namespace MIPStar.Connes.Cascade

open AltPort Crown
open Weighted (budget budget_nonneg budget_zero budget_shift budget_double budget_mul budget_sq)

variable {d n r i j : ℕ} {G : Fin 9 → UnitaryMatrix d} {q a : ℝ}
    {X Y : CMatrix d} {Z : ℕ → CMatrix d}

theorem Motion.linear (h : Motion G q X Y) (hq : 0 ≤ q) :
    Real.sqrt (cost G Y) ≤ Real.sqrt (cost G X)/2 + (2^29+2^22)*q := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  linarith only [h.gain,sq_nonneg (Real.sqrt (cost G X)/2-2^29*q),sq_nonneg q,
    mul_nonneg (Real.sqrt_nonneg (cost G X)) hq]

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

#print axioms Follows.travel
end MIPStar.Connes.Cascade
