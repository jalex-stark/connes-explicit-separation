import Connes.GapFormal.ScoreRate

/-! costscore.tex. A supporting line is a subsolution of the geometric recurrence. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 660000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Score
open Fee Bill BridgeLift

variable {X Y : Op ι} (a : 0 ≤ X) (u : X ≤ 1)


/-- Supporting affine function at the given prediction quality (eq:score). -/
def bar (v : ℝ) : ℝ → ℝ :=
  gain v • (1:ℝ → ℝ) + slope v • (id - v • (1:ℝ → ℝ))

variable {v : ℝ} (p : 1/2 ≤ v) (q : v ≤ 1)
include p q

/-- The supporting line is a subsolution of the discounted recurrence (eq:score). -/
lemma subsolution {x : ℝ} (j : 0 ≤ x) :
    bar v x ≤ 2*x-1+α*(x*bar v x*x) := by
  have g : gain v * den v = 2*v-1 := div_mul_cancel₀ _ (den_pos p q).ne'
  have s : slope v * den v = 2+2*α*v*gain v := div_mul_cancel₀ _ (den_pos p q).ne'
  have d := mul_nonneg (mul_nonneg alpha_pos.le (sq_nonneg (x-v)))
    (add_nonneg (gain_nn p q) (mul_nonneg (slope_nn p q)
      (add_nonneg j (by linarith only [p]))))
  unfold den at g s
  simp only [bar,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,id_eq,smul_eq_mul]
  linarith only [d,g,congrArg (fun a : ℝ => a*(x-v)) s]

/-- Lift the affine subsolution to a positive contraction (eq:score). -/
lemma subop : fc a (bar v) ≤ (2:ℝ) • X - 1 + α • (X*fc a (bar v)*X) := by
  have e : fc a (bar v) ≤ fc a ((2:ℝ) • id - 1 + α • (id * bar v * id)) := by
    apply fc_le
    exact fun i => subsolution p q (eig_nonneg a i)
  simpa only [map_add,map_smul,map_mul,map_sub,map_one,fc_id] using e

include u in
/-- Compare the affine lower bound with an operator supersolution (eq:score). -/
lemma compare {Z : Op ι} (k : Zᴴ = Z)
    (e : (2:ℝ) • X - 1 + α • (X*Z*X) ≤ Z) : fc a (bar v) ≤ Z := by
  apply sub_nonpos.mp
  refine remove_tail (Y:=X*(fc a (bar v)-Z)*X) ?_ alpha_pos.le alpha_lt ?_ ?_
  · rw [conjTranspose_sub,fc_herm,k]
  · refine (sub_le_sub (subop a p q) e).trans_eq ?_
    rw [Matrix.mul_sub,Matrix.sub_mul,smul_sub]
    abel
  · intro r hr hy
    have g := sandwich_le hy a.posSemidef.isHermitian.eq
    rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,← pow_two] at g
    exact g.trans (smul_le_smul_of_nonneg_left ((sq_contr a u).trans u) hr)

#print axioms compare
end Score
end Grove
end MIPStar.GapFormal.ScalePrice
