module

public import Connes.TallGap.Test
public import Connes.Radius.Transport
public import Connes.Radius.Bills

@[expose] public section
/-! Bound a whole family of positive half-rank tests on the stack.
The unscaled bound is normalized by d. The last step renormalizes
to m with the actual coverage ratio. -/

namespace MIPStar.Connes.TallGap

open ThomGame.Analysis Matrix Finset
open Radius (lift lift_test lift_hs total transfer)
open Refine (Channel)
open HalfStack (Stage)
open scoped BigOperators Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d h n m j : ℕ} {U : Fin h → UnitaryMatrix d} {β γ ν a e D g b : ℝ}
variable {c : Channel U β} {s : Aperture.Seed c n γ ν}
variable {ι : Type} [Fintype ι] {X : ι → CMatrix m}

private theorem solve {x y z L V A B : ℝ} (h : g*x ≤ y + z)
    (hz : z ≤ 2^44 * B) (hy : y ≤ 2*L + 8*V) (hv : V ≤ A) :
    g/2*x ≤ L + (4*A + 2^43*B) := by
  linarith only [h,hz,hy,hv]

private theorem contract {P Z : CMatrix d} (hp : IsStarProjection P)
    (hx : Charge.Test P Z) (hz : Z*Z ≤ P) : Z ≤ P := by
  have hh := congrArg star hx.2.1
  rw [StarMul.star_mul,hp.isSelfAdjoint.star_eq,hx.1.isSelfAdjoint.star_eq] at hh
  have ht := star_mul_self_nonneg (P-Z)
  rw [star_sub,hp.isSelfAdjoint.star_eq,hx.1.isSelfAdjoint.star_eq,sub_mul,mul_sub,mul_sub,
    hp.isIdempotentElem.eq,hx.2.1,hh] at ht
  have h := smul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) (add_nonneg ht (sub_nonneg.mpr hz))
  rw [← sub_nonneg]
  convert h using 1
  module

variable (w : Tuned c) (r : Stage s j a e) (C : Stack.Column U r.P m)

theorem bounded (i : ι → Fin n) (hx : ∀ k, Charge.Test (C.E (i k)) (X k))
    (hw : (∑ k, X k * X k) ≤ 1) (k : ι) :
    lift C (i k) (X k) ≤ r.P (i k) := by
  refine contract (r.proj _) (lift_test C r.proj _ (hx k)) ?_
  rw [Radius.lift_sq C _ (hx k)]
  exact (single_le_sum (s:=univ) (f:=fun l => lift C (i k) (X l*X l))
    (fun l _ => Radius.lift_nonneg C _ (Charge.square_pos (hx l).1)) (mem_univ k)).trans
      (Radius.covariance_lift C (i k) hw)

end MIPStar.Connes.TallGap
