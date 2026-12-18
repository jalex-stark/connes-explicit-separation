module

public import Connes.SplitGap.Test
public import Connes.FullCap.Amount
public import Connes.TallGap.Amount
public import Connes.Radius.Transport
public import Connes.Radius.Bills

@[expose] public section
/-! Bound a whole family of positive half-rank tests on the stack.
The unscaled bound is normalized by d. Use the explicit aspect ratio in FullCap. -/

namespace MIPStar.Connes.SplitGap

open ThomGame.Analysis Matrix Finset
open TallGap (bounded Tuned)
open Radius (lift lift_test lift_hs total transfer)
open Refine (Channel)
open FreshGap (bill_pos bill_mass)
open FullCap (price identity)
open HalfStack (Stage)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e D g b : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable {ι : Type} [Fintype ι] {X : ι → CMatrix m}

private theorem solve {x y z L V A B : ℝ} (h : g*x ≤ y + z)
    (hz : z ≤ 2^39 * B) (hy : y ≤ 2*L + 8*V) (hv : V ≤ A) :
    g/2*x ≤ L + (4*A + 2^38*B) := by
  linarith only [h,hz,hy,hv]

variable (w : Tuned c) (r : Stage s j a e) (C : Stack.Column U r.P m)

variable (hj : j ≤ 7) (f : Fits D g) (hnear : Before c j D r.P r.back)
    (t : JointTest.Repels s)
include w hj f hnear t

theorem amount [NeZero d] (hg : 0 < γ)
    (i : ι → Fin n) (hx : ∀ k, Charge.Test (C.E (i k)) (X k)) (hw : (∑ k, X k * X k) ≤ 1) :
    (g/2) * (∑ k, rectHSNorm d (X k)^2) ≤
      (∑ k, matrixIntertwiningEnergy d C.v C.v (X k)) + (4*e + 2^38 * (γ⁻¹ * β^2)) := by
  let Z := fun k => lift C (i k) (X k)
  have ht := sum_le_sum (s := univ) fun k _ =>
    test w r hj f hnear t (i k) (lift_test C r.proj (i k) (hx k)) (bounded r C i hx hw k)
  simp only [lift_hs C _ (hx _),sum_add_distrib,←Finset.mul_sum] at ht
  have hz := (total C i hx hw _ (bill_pos w r)).trans (bill_mass w r hg hj)
  have he := transfer C d i (fun k => (hx k).1) hw
  have hv := C.pieces_energy.trans r.energy
  have hy : (∑ k, matrixCoordinateEnergy U (Z k)) ≤
      2 * (∑ k, matrixIntertwiningEnergy d C.v C.v (X k)) +
      8 * (∑ l, matrixIntertwiningEnergy d C.v U (C.J l)) := by
    simpa only [Z,matrixIntertwiningEnergy_eq_coordinate] using he
  exact solve ht hz hy hv

theorem aggregate [NeZero m] [NeZero d] (hg : 0 < γ)
    (hcost : 4*e + 2^38*(γ⁻¹ * β^2) ≤ 4*(4*b)) :
    Charge.Aggregate C.E C.v (g/2) (4*(4*price d m b)) := by
  intro I inst i X hx hw
  have hl := amount w r C hj f hnear t hg i hx hw
  have hv := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d)
  rw [mul_add,mul_left_comm (d:ℝ) ((g/2)),Finset.mul_sum,Finset.mul_sum
    (a := (d:ℝ))] at hv
  simp only [Stack.scale_norm d m,Stack.scale_energy d m,
    matrixIntertwiningEnergy_eq_coordinate,rectHSNorm_eq_hsNorm,←Finset.mul_sum] at hv
  have hb₁ := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) d)
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (NeZero.pos m) : (0:ℝ) < m)).mp
  rw [mul_add,identity]
  linarith only [hv,hb₁]

end MIPStar.Connes.SplitGap
