import Connes.GapFormal.SortedResult

/-! costscore.tex eq:score at the Scale Price constants. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

namespace Score
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Real

variable {x y c t v : ℝ}

/-- The exact degree and incidence losses. -/
def edge := 1 - Grove.h - W.s₀
/-- Denominator in the discounted success gain. -/
def den (v : ℝ) := 1-α*v^2
/-- Gain contributed by a predicted label of the specified quality. -/
def gain (v : ℝ) := (2*v-1)/den v
/-- Slope of the supporting line for the discounted gain. -/
def slope (v : ℝ) := (2+2*α*v*gain v)/den v

/-- The success price is positive. -/
lemma k_pos : 0 < κ₀ := by norm_num [κ₀]

/-- The discounted gain denominator is positive in the test range. -/
lemma den_pos (p : 1/2 ≤ v) (q : v ≤ 1) : 0 < den v := by
  have f : v^2 ≤ 1 := by nlinarith only [p,q]
  unfold den
  linarith only [alpha_lt,mul_le_mul_of_nonneg_left f alpha_pos.le]

/-- The gain is nonnegative from the fallback threshold onward. -/
lemma gain_nn (p : 1/2 ≤ v) (q : v ≤ 1) : 0 ≤ gain v :=
  div_nonneg (by linarith only [p]) (den_pos p q).le

/-- The supporting line has nonnegative slope. -/
lemma slope_nn (p : 1/2 ≤ v) (q : v ≤ 1) : 0 ≤ slope v := by
  have c := gain_nn p q
  have h := alpha_pos
  have w : 0 < v := by linarith only [p]
  exact div_nonneg (by positivity) (den_pos p q).le

/-- A shifted quadratic certificate for the quartic margin. -/
theorem rate (p : 0 ≤ t) (q : t ≤ 1/2) :
    θ ≤ 2*t*(edge-t)+θ*κ₀*gain (1-t) := by
  rw [gain,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (den_pos
    (by linarith only [q]) (by linarith only [p]))]
  have g := sq_nonneg (t-43259/1000000)
  have h := mul_nonneg g (sub_nonneg.mpr q)
  have j := mul_nonneg h (sub_nonneg.mpr q)
  unfold edge θ κ₀ Grove.h W.s₀ den α ν Fee.d β lam
  linarith only [p,g,h,j]

end Score
end Grove
end

/-! costscore.tex. A supporting line is a subsolution of the geometric recurrence (eq:score). -/
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Score
open Fee Bill BridgeLift

section
variable {X Y : Op ι} (a : 0 ≤ X) (u : X ≤ 1)

/-- Supporting affine function at the given prediction quality. -/
def bar (v : ℝ) : ℝ → ℝ :=
  gain v • (1:ℝ → ℝ) + slope v • (id - v • (1:ℝ → ℝ))

variable {v : ℝ} (p : 1/2 ≤ v) (q : v ≤ 1)
include p q

/-- The supporting line is a subsolution of the discounted recurrence. -/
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

/-- Lift the affine subsolution to a positive contraction. -/
lemma subop : fc a (bar v) ≤ (2:ℝ) • X - 1 + α • (X*fc a (bar v)*X) := by
  have e : fc a (bar v) ≤ fc a ((2:ℝ) • id - 1 + α • (id * bar v * id)) := by
    apply fc_le
    exact fun i => subsolution p q (eig_nonneg a i)
  simpa only [map_add,map_smul,map_mul,map_sub,map_one,fc_id] using e

include u in
/-- Compare the affine lower bound with an operator supersolution. -/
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

end

/-! costscore.tex eq:score. Retain only the predicted effect in the mean channel. -/
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

section
variable (k : A)

/-- The successful effect covers twice the dual minus the identity. -/
lemma fallback_bound : (2:ℝ) • m.Z - 1 ≤ m.good := by
  let r : ℝ → ℝ := (2:ℝ) • id - 1
  have g : m.part r ≤ m.part (id^2) := by
    apply m.part_le
    intro z _ _
    change 2*z-1 ≤ z^2
    linarith only [sq_nonneg (z-1)]
  have c := m.decomp r
  rw [show r (1/2) = 0 by change (2:ℝ)*(1/2)-1=0; norm_num,zero_smul,zero_add] at c
  rw [c,m.part_good] at g
  simpa only [r,map_sub,map_smul,map_one,fc_id] using g

omit [Fintype A] in
/-- Insert the effect of a chosen prediction into the mean channel. -/
lemma retain {X : Op ι} (p : 0 ≤ X) :
    prediction S f k * X * prediction S f k ≤ L S X := by
  refine (weighted_jensen (Pts) (matchAt S f k) (fun z => mean_star S z (f k z)) p).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun j => (S.M z).E j * X * (S.M z).E j)
    (fun i _ => self_nn p (mean_star S z i)) (mem_univ (f k z))

/-- The resolvent of success dominates the supporting line of a prediction. -/
lemma resolvent_lower {v : ℝ} (p : 1/2 ≤ v) (q : v ≤ 1) :
    fc (prediction_pos S f k) (bar v) ≤ resol S m.good := by
  apply compare _ (prediction_cap S f k) p q (resol_star S m.good_pos.posSemidef.isHermitian.eq)
  have g : prediction S f k ≤ m.Z := m.lower (some k)
  have r := sub_le_sub (smul_le_smul_of_nonneg_left g (by norm_num : (0:ℝ) ≤ 2))
    (le_refl (1 : Op ι))
  refine (add_le_add (r.trans (fallback_bound m))
    (smul_le_smul_of_nonneg_left (retain (f:=f) k (resol_pos S m.good_pos))
      alpha_pos.le)).trans_eq ?_
  exact (sub_eq_iff_eq_add.mp (step_resol S m.good)).symm

end

/-! From a good label to the trace inequality. -/
variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)

include p g in
/-- Turn the predicted mass of one label into a resolvent trace bound. -/
theorem lower (k : A) {v : ℝ} (l : 1/2 ≤ v) (r : v ≤ 1)
    (hit : v ≤ tr (prediction S f k*X)) :
    gain v ≤ tr (resol S m.good * X) := by
  refine le_trans ?_ (bound_left (resolvent_lower m k l r) p)
  simp only [bar,map_add,map_sub,map_smul,map_one,fc_id,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,tr_add,tr_sub,tr_smul,g,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (slope_nn l r) (sub_nonneg.mpr hit))

/-- Collision loss plus the directional variance price. -/
def debit (S : Scan F ι) (X : Op ι) :=
  1-Flow.collision S X + 433/100*tr (Channel.variance (primary S)*X)

/-- costdirections.tex eq:momentgoal, using the charged loss at this bound. -/
def Moment (S : Scan F ι) (f : A → Point F → F) : Prop :=
  ∀ X : Op ι, 0 ≤ X → tr X = 1 → debit S X ≤ θ →
    ∃ (k : A) (t : ℝ), 0 ≤ t ∧ t < 1/2 ∧
      1-t ≤ tr (prediction S f k*X) ∧ 2*t*(edge-t) ≤ debit S X

/-- Deduce the decoder's sorted score from the moment estimate. -/
theorem scored (s : Moment S f) : Flow.Scored m := by
  intro X p g
  change θ ≤ debit S X + _
  have v := mul_pos θ_pos k_pos
  rcases le_total θ (debit S X) with e|e
  · exact e.trans (le_add_of_nonneg_right
      (mul_nonneg v.le (positive_pair (resol_pos S m.good_pos) p)))
  obtain ⟨k,t,a,b,c,d⟩ := s X p g e
  have z := lower m p g k (by linarith only [b] : 1/2 ≤ 1-t) (by linarith only [a]) c
  exact (rate a b.le).trans (add_le_add d (mul_le_mul_of_nonneg_left z v.le))

end Score
end Grove

end MIPStar.GapFormal.ScalePrice
