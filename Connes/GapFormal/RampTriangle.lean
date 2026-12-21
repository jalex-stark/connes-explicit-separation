import Connes.GapFormal.RampReduction

/-! costramp.tex. Integrals normalized by t²/(t−1) (sec:ramp). -/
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

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Ramp
open BridgeLift Bill Penalty Set
open scoped Matrix.Norms.L2Operator

variable {u : ℝ} {G : ℝ → Op ι} {V : Op ι}

namespace Grid

variable (Q : Grid) (f g : ℝ → ℝ)

/-- Divide the finite quadrature integral by the ramp normalization. -/
def normInt (f : ℝ → ℝ) := Q.avg f / scale

/-- Recover the raw quadrature by multiplying by the normalization. -/
lemma rescale : scale * Q.normInt f = Q.avg f := mul_div_cancel₀ _ spos.ne'

/-- The normalized integral preserves addition. -/
lemma norm_add : Q.normInt (fun u => f u + g u) = Q.normInt f + Q.normInt g := by
  rw [normInt,Grid.add,add_div,normInt,normInt]

/-- The normalized integral preserves differences. -/
lemma norm_sub : Q.normInt (fun u => f u - g u) = Q.normInt f - Q.normInt g := by
  rw [normInt,Grid.sub,sub_div,normInt,normInt]

/-- Pull a left scalar through the normalized integral. -/
lemma norm_mul (r : ℝ) : Q.normInt (fun u => r*f u) = r*Q.normInt f := by
  rw [normInt,Grid.mul,mul_div_assoc,normInt]

/-- Pull a right scalar through the normalized integral. -/
lemma norm_mul' (r : ℝ) : Q.normInt (fun u => f u*r) = Q.normInt f*r := by
  rw [normInt,Grid.mul',normInt]; ring

/-- Interchange normalized integration with a finite sum. -/
lemma norm_sum (h : ℝ → A → ℝ) :
    Q.normInt (fun u => ∑ a, h u a) = ∑ a, Q.normInt (fun u => h u a) := by
  simp only [normInt,Q.sum,Finset.sum_div]

/-- Interchange normalized integration with an expectation. -/
lemma norm_draw (p : Draw A) (h : ℝ → A → ℝ) :
    Q.normInt (fun u => p.E (h u)) = p.E (fun a => Q.normInt fun u => h u a) := by
  simp only [Draw.E,Q.norm_sum,Q.norm_mul]

/-- Normalized integration preserves order. -/
lemma norm_mono {f g : ℝ → ℝ} (h : ∀ u, f u ≤ g u) : Q.normInt f ≤ Q.normInt g :=
  div_le_div_of_nonneg_right (Q.mono h) spos.le

/-- The normalized integral of a nonnegative function is nonnegative. -/
lemma norm_nn {f : ℝ → ℝ} (h : ∀ u, 0 ≤ f u) : 0 ≤ Q.normInt f :=
  div_nonneg (Q.nonneg h) spos.le

/-- Pointwise equality gives equality of normalized integrals. -/
lemma norm_cong {f g : ℝ → ℝ} (h : ∀ u, f u = g u) : Q.normInt f = Q.normInt g := by
  rw [funext h]

end Grid
end Ramp
end Grove
end MIPStar.GapFormal.ScalePrice

/-! Minkowski for the normalized ramp measure in costscaleprice.tex. -/
namespace MIPStar.GapFormal.ScalePrice.Grove.Ramp
open Real Set Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1200000

variable {x y u : ℝ}
open Bill Connes.Dinur.BridgeLift

variable {I : Type}
open Real Finset Signal

namespace Grid

variable (Q : Grid) {f g h : ℝ → ℝ}

/-- Apply the root mean square triangle inequality under normalized quadrature (sec:scaleprice). -/
theorem lift (l : ∀ u, √(h u) ≤ √(f u)+√(g u))
    (p : ∀ u, 0 ≤ f u) (q : ∀ u, 0 ≤ g u) :
    √(Q.normInt h) ≤ √(Q.normInt f) + √(Q.normInt g) := by
  have w (j : Fin Q.n) := div_nonneg (Q.pos j) spos.le
  have e (r : ℝ → ℝ) : Q.normInt r = ∑ j, Q.w j/scale * r (Q.node j) := by
    simp only [normInt,avg,Finset.sum_div,div_mul_eq_mul_div]
  rw [e,e,e]
  apply sum_triangle (fun j => mul_nonneg (w j) (p _))
    (fun j => mul_nonneg (w j) (q _))
  intro j
  rw [sqrt_mul (w j),sqrt_mul (w j),← mul_add,mul_pow,sq_sqrt (w j)]
  exact mul_le_mul_of_nonneg_left (sqrt_le_iff.mp (l _)).2 (w j)

end Grid
end MIPStar.GapFormal.ScalePrice.Grove.Ramp
