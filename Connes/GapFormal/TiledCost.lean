import Connes.GapFormal.ReturnMean
import Connes.GapFormal.RootFactor

/-! Dinur/paper/costcoherent.tex eq:coherentcost with the refined
constant of costpacked.tex eq:packedprice. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)

variable [DecidableEq κ] (D : Z × H → Projectors (A × B) κ)
  {R : Z → A → Op ι} {T : P → Op ι}

omit [DecidableEq P] in
/-- The averaged corrected norm is subadditive in the input matrix (eq:coherentcost). -/
lemma corrected_sum (f : Z → P → A) (g : H → P → B) (μ : Draw Z) (ν : Draw H)
    (R : Z → A → Op ι) (Y Y₁ Y₂ : Matrix κ ι ℂ) (e : Y₁+Y₂=Y) :
    √((μ.product ν).E (corrected C D f g R Y)) ≤
    √((μ.product ν).E (corrected C D f g R Y₁))+
    √((μ.product ν).E (corrected C D f g R Y₂)) := by
  unfold corrected
  refine stack_triangle _ (fun z a => sqF_nn _) (fun z a => sqF_nn _) ?_
  intro z a
  rw [← e,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul]
  exact triangle _ _

/-- Separate the pinched and off-diagonal parts of the polar factor in the corrected cost
(eq:coherentcost). -/
theorem OneHit.split_cost (Y : Matrix κ ι ℂ) (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : 0 ≤ δ) (hc : 0 ≤ χ) (hr : ∀ z a, Orth (R z a)) (ht : ∀ i, Orth (T i))
    (e : OneHit μ f R T δ) :
    √((μ.product ν).E (corrected C D f g R Y)) ≤
    √δ*√(∑ i, sqF (C.E i*(polar Y).X*C.E i*T i))+
    √(δ+2*√(χ*δ))*√(sqF (off C (polar Y).X)) := by
  let p := polar Y
  have ha : p.V*pinch C p.X+p.V*off C p.X=Y := by
    rw [← Matrix.mul_add,off,add_comm,sub_add_cancel,p.factor]
  have hb := e.off_cost C hd ht D (p.V*off C p.X) hf hg hc hr
  have he := hb.trans (mul_le_mul_of_nonneg_left (left p.contract _) (by positivity))
  rw [← sqrt_mul hd,← sqrt_mul (by positivity : 0 ≤ δ+2*√(χ*δ))]
  refine (corrected_sum C D f g μ ν R Y _ _ ha).trans ?_
  exact add_le_add (sqrt_le_sqrt (e.diag_cost C D p ν g)) (sqrt_le_sqrt he)

/-- The omitted part is paid for by the actual measured discrepancy. Additional public fields in
the joint comparison can only improve it (eq:coherentcost). -/
theorem Collision.drop_cost (Y : Matrix κ ι ℂ)
    (hf : Collision μ f δ) (hg : Collision ν g χ)
    (hd : δ ≤ 1) (hc : 0 ≤ χ) (hc' : χ < 1) :
    √(sqF (off C (polar Y).X)) ≤
      √(2/(1-χ))*√(lost C Y D (μ.product ν) (jointLabel f g)) := by
  have he : Collision (μ.product ν) (jointLabel f g) χ :=
    fun i j hij => (hf.product hg hc i j hij).trans (mul_le_of_le_one_right hc hd)
  have h := he.controls Y C D hc
  have ht := sub_pos.mpr hc'
  rw [← sqrt_mul (by positivity : 0 ≤ 2/(1-χ)),div_mul_eq_mul_div]
  exact sqrt_le_sqrt ((le_div_iff₀' ht).mpr h)

#print axioms corrected_sum
#print axioms OneHit.split_cost
#print axioms Collision.drop_cost
end MIPStar.GapFormal.HS
