import Connes.GapFormal.JointData

/-! Dinur/paper/costweighted.tex eq:bothprice. The scalar functions
of T, defined on the whole closed interval 0 ≤ t ≤ 1+ε. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

open Fee
variable [DecidableEq ι]

variable {T U C V N E : Op ι}

namespace Fee

/-- Complement of the squared survival factor (eq:bothprice). -/
def edge (t : ℝ) := 1-(1-t)^2
/-- Denominator of the geometric price (eq:bothprice). -/
def den (t : ℝ) := 1+d*edge t
/-- Scalar price solving the discounted recurrence for squared survival (eq:bothprice). -/
def frac (t : ℝ) := (c*t-d*t^2) / den t
/-- Scalar weight for a single survival factor (eq:bothprice). -/
def weight (t : ℝ) := 1 / (1+d*t)
/-- Price left after subtracting the squared survival contribution (eq:bothprice). -/
def margin (t : ℝ) := c*t-(1-t)^2*frac t

/-- The excess weight is less than one (eq:bothprice). -/
lemma eps_lt : ε < 1 := by norm_num [ε,scale,m,chi]

variable {t : ℝ} (h : t ∈ Set.Icc (0:ℝ) (1+ε))
include h

/-- The spectral edge is nonnegative on the allowed interval (eq:bothprice). -/
lemma edge_nn : 0 ≤ edge t := by
  rw [edge,show 1-(1-t)^2 = t*(2-t) by ring]
  exact mul_nonneg h.1 (by linarith only [h.2,eps_lt])

/-- The geometric price denominator is positive (eq:bothprice). -/
lemma den_pos' : 0 < den t := by
  have e := mul_nonneg d_pos.le (edge_nn h)
  unfold den; linarith only [e]

/-- The scalar price solves its discounted recurrence (eq:bothprice). -/
lemma recurrence_p :
    frac t = (1-α)*(s*t) + α*edge t + α*((1-t)*frac t*(1-t)) := by
  have hd := den_pos' h
  have hp : den t*frac t = c*t-d*t^2 := by rw [frac,mul_div_cancel₀ _ hd.ne']
  unfold den c edge at hp
  rw [α,ν,edge]
  have hh := d_pos
  field_simp
  linarith only [hp]

/-- The scalar weight solves its discounted recurrence (eq:bothprice). -/
lemma recurrence_w :
    weight t = 1-α + α*(weight t*(1-t)) := by
  have hd := d_pos
  have he := h.1
  rw [α,ν,weight]
  field_simp
  ring

end Fee
open BridgeLift Unitary

/-- A scalar upper bound bounds each eigenvalue (eq:bothprice). -/
lemma eig_ceiling (h : 0 ≤ T) {a : ℝ} (e : T ≤ a • (1 : Op ι)) (i : ι) :
    eig h i ≤ a := by
  have hh : 0 ≤ act h (a • (1 : ι → ℝ) - eig h) := by
    rw [map_sub,map_smul,map_one,act_eig]; exact sub_nonneg.mpr e
  have hd := hh.posSemidef
  change (conjStarAlgAut ℂ _ h.posSemidef.isHermitian.eigenvectorUnitary
    (diagonal (Complex.ofReal ∘ (a • (1 : ι → ℝ) - eig h)))).PosSemidef at hd
  rw [conjStarAlgAut_apply,isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff] at hd
  simpa only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_nonneg] using
    Complex.zero_le_real.mp (hd i)

namespace Joint
variable (j : Joint T U C V N E)
include j in
/-- The spectrum of the mixed loss lies in the test interval (eq:bothprice). -/
lemma interval (i : ι) : eig j.tp i ∈ Set.Icc (0:ℝ) (1+ε) :=
  ⟨eig_nonneg j.tp i,eig_ceiling j.tp j.tu i⟩

/-- Apply the scalar weight to the mixed loss (eq:bothprice). -/
def W := act j.tp (weight ∘ eig j.tp)
/-- Apply the geometric price to the mixed loss (eq:bothprice). -/
def P := act j.tp (frac ∘ eig j.tp)
/-- Apply the remaining price to the mixed loss (eq:bothprice). -/
def G := act j.tp (margin ∘ eig j.tp)

/-- The weight operator is Hermitian (eq:bothprice). -/
lemma W_star : j.Wᴴ = j.W := act_hermitian j.tp _
/-- The price operator is Hermitian (eq:bothprice). -/
lemma P_star : j.Pᴴ = j.P := act_hermitian j.tp _

#print axioms recurrence_p
#print axioms recurrence_w
#print axioms interval
end Joint
end Channel
end MIPStar.GapFormal.ScalePrice
