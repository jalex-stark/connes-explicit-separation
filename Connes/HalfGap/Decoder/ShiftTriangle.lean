import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.StackFactors
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costrest.tex. Directional deviations are removed
before summing the two contributions to the residual energy. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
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
open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)
local notation "Aₓ" => (primary (S₁))
local notation "Bₓ" => (primary (S₂))

/-- Evaluate the squared difference of lifted actions on a vector (sec:inspect). -/
lemma defect_square (X : Op ι) (Y : Op κ) (h : 0 ≤ X) (k : 0 ≤ Y) :
    ip v (((AL).op X - (BR).op Y)^2 *ᵥ v) = N₂ (defect v X Y) := by
  exact form_sq (by rw [conjTranspose_sub,
    ((AL).positive h).posSemidef.isHermitian.eq,((BR).positive k).posSemidef.isHermitian.eq]) v

/-- Sum the individual squared differences to obtain the mean point discrepancy (sec:inspect). -/
theorem defect_cost :
    (Pts).E (fun z => ∑ a, N₂ (defect v (Aₓ z a) (Bₓ z a))) =
      gapCost v (S₁) (S₂) := by
  simp only [gapCost,meanGap,m_ip,sum_mulVec,ip_sum_r]
  refine Draw.cong _ fun z => sum_congr rfl fun a _ => ?_
  exact (defect_square v _ _ (((S₁).M z).posSemidef a).nonneg
    (((S₂).M z).posSemidef a).nonneg).symm

/-- Mean squared error under the compressed opposite action (sec:inspect). -/
def priceY :=
  (Pts).E (fun z => ∑ a, sqF (YT*(Aₓ z a) - shift n (Bₓ z a)*YT))

/-- Bound the compressed error by adding the two root costs (sec:inspect). -/
theorem shift_triangle :
    priceY v M N n ≤ (√(gapCost v (S₁) (S₂)) + √(pair v 1 n.compressed))^2 := by
  rw [← extra_cost,← defect_cost]
  apply (sqrt_le_iff.mp ?_).2
  unfold priceY
  refine stack_triangle _ (fun z a => sq_nonnegative _) (fun z a => sq_nonnegative _) ?_
  intro z a
  simp only [primary]
  rw [split_shift v n (mean_star _ _ _) (mean_star _ _ _)]
  exact (Stack.vector_add _ _).trans (pow_le_pow_left₀ (by positivity)
    (add_le_add (sqrt_le_sqrt (root_drop _ _)) le_rfl) _)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex, costrest.tex. The actual square root
of the residual state and its one-orientation energy estimate. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

/-- Square root of the marginal weighted by Grove's W (sec:grove). -/
def base := (polar YT).X

/-- The polar factor used for the residual state is positive (sec:grove). -/
lemma base_pos : 0 ≤ base v n := (polar YT).pos

/-- The polar factor squares to the residual density (sec:grove). -/
lemma base_sq : base v n * base v n = residual v n := by
  rw [base,(polar YT).gram,conjTranspose_conjTranspose]
  exact residual_gram v n
end Grove

namespace Grove
open HS Channel Wire Leakage Decoder Real Curve
variable {A F ι κ : Type} [Fintype A] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable (v : ι × κ → ℂ)
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)
local notation "Bₓ" => (primary (S₂))

/-- Bound the residual energy in one orientation (sec:grove). -/
theorem energy_bound :
    energy (S₁) (base v n) ≤ pair v V₁ n.W +
      (√(gapCost v (S₁) (S₂)) + √(pair v 1 n.compressed))^2 := by
  have a := common_energy (S₁) (polar YT)
    (fun z i => shift n (Bₓ z i)) (fun z i => shift_star n (mean_star _ z i))
  rw [conjTranspose_conjTranspose,residual_gram,residual,weighted_trace] at a
  exact a.trans (add_le_add le_rfl (shift_triangle v M N n))

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex joint cost. Average the two
orientations before charging for any compression of the opposite side. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)

/-- Mean residual energy over both orientations (sec:scaleprice). -/
def energy₂ :=
  (energy (S₁) (base v n) + energy (S₂) (base (reverse v) m))/2

/-- The oriented budget dominates the point discrepancy (sec:scaleprice). -/
lemma gap_work : gapCost v (S₁) (S₂) ≤ work v M N m :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (pair_nn v m.N_pos (Player.primary_pos _)))

/-- The averaged budget after subtracting residual variance is nonnegative (sec:scaleprice). -/
lemma nonneg_work : 0 ≤ 2*e.rawP M N v-2*vW v M N m n := by
  rw [← active_split]
  exact div_nonneg (add_nonneg (work_nn ..) (work_nn ..)) (by norm_num)

/-- Bound energy using residual variance, ordinary loss and prediction error (sec:scaleprice). -/
theorem energy_price : energy₂ v M N m n ≤ vW v M N m n +
    (√(2*e.rawP M N v-2*vW v M N m n) + √(6*err₂ v m n))^2 := by
  have a := energy_bound v M N n
  have b := energy_bound (reverse v) N M m
  have r := root_two (gap_nn (e:=e) v M N) (compressed_nn v n)
    (gap_nn (e:=e) (reverse v) N M) (compressed_nn (reverse v) m)
  have c := div_le_div_of_nonneg_right
    (add_le_add (gap_work v M N m) (gap_work (reverse v) N M n)) (by norm_num : (0:ℝ) ≤ 2)
  rw [active_split] at c
  simp only [flip_pair] at b r
  have j := (sqrt_le_iff.mp (r.trans
    (add_le_add (sqrt_le_sqrt c) (sqrt_le_sqrt (mass_price v m n))))).2
  unfold energy₂ vW
  unfold vW at j
  linarith only [a,b,j]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex, fluctuation input. For the fixed
parameters R₁ equals q₁. Prove the bound directly in operator order. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
open Fee
variable (j : ℕ)
local notation "C₁" => (Channel.variance (primary S))
open Bill

/-- The remaining signed operator after the two batch deductions (sec:ramp). -/
def remainderOp := a₁ • C₁ + b₁ • L S C₁ + G₀ • m.good

/-- The complement of primary variance is positive (sec:ramp). -/
lemma variance_capacity : 0 ≤ 1-C₁ := by
  rw [← L_one]
  exact L_pos S 1 zero_le_one

/-- Bound the geometric remainder by the initial variance price (sec:ramp). -/
theorem fluct_cap : geo S (remainderOp m) ≤ q₁ • (1:Op ι) := by
  have b : b₁ • L S C₁ ≤ 0 := by
    rw [← neg_nonneg,← neg_smul]
    exact smul_nonneg (neg_nonneg.mpr b_neg.le) (L_pos _ _ (Player.primary_pos _))
  have g : G₀ • m.good ≤ q₁ • (1-C₁) :=
    (smul_le_smul_of_nonneg_left m.good_cap g_pos.le).trans
      (smul_le_smul_of_nonneg_right g_le (variance_capacity (S:=S)))
  have a : remainderOp m ≤ a₁ • C₁ + q₁ • (1-C₁) :=
    add_le_add (add_le_of_nonpos_right b) g
  rw [← resol_step S (geo S _),← resol_step S (q₁ • (1:Op ι))]
  apply resol_mono
  rw [step_geo,map_smul,step_eq,L_one]
  refine (smul_le_smul_of_nonneg_left a w_pos.le).trans_eq ?_
  unfold q₁ w
  module
variable {X : Op ι}

/-- Mass lost in replacing line pinching by the mean channel equals the variance trace
(sec:ramp). -/
lemma fluct_mass :
    tr (D S X - L S X) = tr (C₁*X) := by
  have a := D_trace S 1 X
  have b := L_trace S 1 X
  rw [D_one,Matrix.one_mul,Matrix.one_mul] at a
  rw [L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub,Matrix.one_mul] at b
  rw [tr_sub]
  linarith only [a,b]

/-- Separate the mean channel input and pay for the remaining fluctuation (sec:ramp). -/
theorem fluctuate (h : 0 ≤ X) :
    tr (remainderOp m*geo S (D S X)) ≤
    tr (L S (geo S (remainderOp m))*X) + q₁*tr (C₁*X) := by
  have g := bound_left (fluct_cap m) (sub_nonneg.mpr (compare_channels S _ h))
  rw [Matrix.smul_mul,Matrix.one_mul,tr_smul,fluct_mass,Matrix.mul_sub,tr_sub] at g
  rw [← geo_trace,L_trace]
  linarith only [g]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex. The two traces on the residual input
and the same traces after averaging the remaining length geometrically. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
open Fee
variable (j : ℕ)
local notation "C₁" => (Channel.variance (primary S))
local notation "C₂" => (Channel.variance (primary R))
variable (X : Op ι) (Y : Op κ)

/-- Average of two iterated observables paired with opposite residuals (sec:ramp). -/
def track :=
  (pair v (repeatL S j X) n.W + pair v m.W (repeatL R j Y))/2

/-- Continue a fixed length by an independent geometric tail (sec:ramp). -/
def future := track v m n j (geo S X) (geo R Y)

/-- Directional variance contribution at a specified length (sec:ramp). -/
def lengthC := track v m n j C₁ C₂

/-- Directional variance after the geometric continuation (sec:ramp). -/
def futureC := future v m n j C₁ C₂

/-- Successful mass after the geometric continuation (sec:ramp). -/
def futureS := future v m n j m.good n.good

/-- Weighted cost of both future contributions (sec:ramp). -/
def futureCost := Bill.u*futureC v m n j + Bill.G₀*futureS v m n j

/-- Unroll the geometric average after a fixed word (sec:ramp). -/
lemma geo_word :
    repeatL S j (geo S X) =
    Bill.w • repeatL S j X + α • repeatL S (j+1) (geo S X) := by
  rw [prev]
  change repLin S j (geo S X) =
    Bill.w • repLin S j X + α • repLin S j (L S (geo S X))
  conv_lhs => rw [geo_eq,map_add,map_smul,map_smul]
  rfl

/-- Separate the first term of the future observable (sec:ramp). -/
theorem future_step :
    future v m n j X Y =
    Bill.w*track v m n j X Y + α*future v m n (j+1) X Y := by
  unfold future track
  rw [geo_word,geo_word (S:=R)]
  simp only [pair_add_left,pair_add_right,pair_smul_l,pair_smul_r]
  ring

/-- Bound a continued observable by the initial residual mass (sec:ramp). -/
theorem future_cap (h : X ≤ 1) (g : Y ≤ 1) :
    future v m n j X Y ≤ res₂ v m n := by
  rw [future,track,res₂,add_comm (pair v m.W 1)]
  exact div_le_div_of_nonneg_right (add_le_add
    (pair_le_l v ((rep_mono S j (geo_bound S h)).trans (rep_le ..)) n.W_pos)
    (pair_le_r v m.W_pos ((rep_mono R j (geo_bound R g)).trans (rep_le ..)))) (by norm_num)

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex. The increase of full trace loss
covers the next directional term for both residual densities. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
variable (j : ℕ)
local notation "p₂" => (e.rawP M N v)
local notation "δ" => (slack v (e:=e) M N)
open Fee

omit [DecidableEq F] in
/-- Primary variance is at most the identity (sec:ramp). -/
lemma variance_one (S : Scan F ι) : Channel.variance (primary S) ≤ 1 := by
  have a := L_pos S 1 zero_le_one
  rwa [L_one,sub_nonneg] at a

/-- Charge the next directional variance to the increase in lost mass (sec:ramp). -/
theorem consume : lengthC v m n j ≤ p₂+δ j-δ (j+1) := by
  have a := pair_le_r v (rep_pos (S₁) j _ (Player.primary_pos (S₁))) n.W_le
  have b := pair_le_l v m.W_le (rep_pos (S₂) j _ (Player.primary_pos (S₂)))
  simp only [lengthC,track,slack,lost,volume,Nat.cast_add,Nat.cast_one,prev,L_one,
    rep_sub,pair_sub_l,pair_sub_r]
  linarith only [a,b]

/-- Bound the future cost uniformly in the starting length (sec:ramp). -/
lemma future_limit :
    futureCost v m n j ≤ (Bill.u+Bill.G₀)*res₂ v m n := by
  rw [futureCost,add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (future_cap v m n j _ _ (variance_one _) (variance_one _))
      Bill.u_pos.le)
    (mul_le_mul_of_nonneg_left (future_cap v m n j _ _ m.good_le n.good_le) Bill.g_pos.le)

/-- Split the future cost into current and discounted future terms (sec:ramp). -/
lemma expand_future :
    futureCost v m n j = Bill.w*(Bill.u*lengthC v m n j + Bill.G₀*survived v m n j) +
      α*futureCost v m n (j+1) := by
  unfold futureCost futureC futureS
  rw [future_step v m n j V₁ V₂,future_step v m n j m.good n.good]
  unfold lengthC track survived
  ring

/-- The mean prediction error is nonnegative (sec:ramp). -/
lemma err_nn : 0 ≤ err₂ v m n :=
  div_nonneg (add_nonneg (bad_pos ..) (bad_pos ..)) (by norm_num)

/-- Apply the tail estimate after the first length (sec:ramp). -/
theorem after_one : futureCost v m n 2 ≤ Bill.bound p₂ (err₂ v m n) δ 2 := by
  have hp := ((vW_nn v M N m n).trans (vW_le v M N m n)).trans (variance_cap v e M N)
  exact Bill.tail _ hp (err_nn v M N m n) (slack_nn v M N) (future_limit v M N m n)
    (expand_future v M N m n) (consume v M N m n)
    (fun k hk => transfer_price v M N m n k (by omega))

/-- Price the principal contribution keeping the first residual variance deduction (sec:ramp). -/
theorem principal_price :
    Bill.a₁*futureC v m n 1 + Bill.b₁*futureC v m n 2 + Bill.G₀*futureS v m n 1 +
      Bill.q₁*vW v M N m n ≤ Bill.cost p₂ (vW v M N m n) (err₂ v m n) := by
  have a : δ 1 ≤ p₂-vW v M N m n := by
    rw [slack,loss_one,Nat.cast_one,one_mul]
    exact sub_le_sub_left (vW_le v M N m n) _
  have r := transfer_price v M N m n 1 (by norm_num)
  norm_num only [Nat.cast_one, mul_one,show (1:ℝ)+2 = 3 by norm_num] at r
  have b := Bill.head (slack_nn v M N 2) a (consume v M N m n 1) r (after_one v M N m n)
  rw [futureCost] at b
  unfold futureC futureS
  rw [future_step v m n 1 V₁ V₂,future_step v m n 1 m.good n.good,Bill.initial]
  exact b

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costbatch.tex. Combine the principal and fluctuation
inputs, with both negative coefficients kept after the positive inverse. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "V₁" => (Channel.variance (primary (S₁)))
variable (j : ℕ)
local notation "p₂" => (e.rawP M N v)
open Bill

omit [DecidableEq F] in
/-- Geometric averaging commutes with a single mean channel step (sec:ramp). -/
lemma commute_geo (S : Scan F ι) (X : Op ι) :
    geo S (L S X) = L S (geo S X) := by
  apply step_inj S
  rw [step_geo,step_eq]
  have e := congrArg (L S) (step_geo S X)
  rwa [step_eq,L_sub,L_scale,L_scale,eq_comm] at e

/-- Express the principal term via the two geometric observables (sec:ramp). -/
lemma expand_remainder :
    pair v (L (S₁) (geo (S₁) (remainderOp m))) n.W =
    a₁*pair v (repeatL (S₁) 1 (geo (S₁) V₁)) n.W +
    b₁*pair v (repeatL (S₁) 2 (geo (S₁) V₁)) n.W +
    G₀*pair v (repeatL (S₁) 1 (geo (S₁) m.good)) n.W := by
  simp only [remainderOp,map_add,map_smul,L_add,L_scale,commute_geo,pair_add_left,
    pair_smul_l]
  rfl

/-- Price the fluctuation of one residual input by its directional variance (sec:ramp). -/
theorem one_remainder :
    post v M N n (remainderOp m) ≤
      a₁*pair v (repeatL (S₁) 1 (geo (S₁) V₁)) n.W +
      b₁*pair v (repeatL (S₁) 2 (geo (S₁) V₁)) n.W +
      G₀*pair v (repeatL (S₁) 1 (geo (S₁) m.good)) n.W + q₁*pair v V₁ n.W := by
  have a := fluctuate m (residual_pos v n)
  rw [residual,weighted_trace,weighted_trace,expand_remainder] at a
  exact a

/-- Combine both orientations of the principal and fluctuation estimates (sec:ramp). -/
theorem remainder_price :
    (post v M N n (remainderOp m) + post (reverse v) N M m (remainderOp n))/2 ≤
    Bill.cost p₂ (vW v M N m n) (err₂ v m n) := by
  have a := one_remainder v M N m n
  have b := one_remainder (reverse v) N M n m
  simp only [flip_pair] at b
  have c := principal_price v M N m n
  unfold futureC futureS future track vW at c
  unfold vW
  linarith only [a,b,c]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costreuse.tex eq:returnflow and costbatch.tex
eq:mr. Use the full charge only after taking the positive inverse. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "C₁" => (Channel.variance (primary S))
open Fee Bill

/-- The positive operator K of the two-penalty argument (eq:returnflow). -/
def chargeOp := c₀ • C₁ + (lam/2) • leaked S + G₀ • m.good

/-- The charge operator is positive (eq:returnflow). -/
lemma charge_pos : 0 ≤ chargeOp m :=
  add_nonneg (add_nonneg (smul_nonneg (by norm_num [c₀]) (Player.primary_pos _))
    (smul_nonneg half_price (leaked_pos _))) (smul_nonneg g_pos.le m.good_pos)

/-- Bound the full charge by the remainder plus leakage and variance (eq:returnflow). -/
theorem deduction : chargeOp m ≤
    remainderOp m + (lam/2) • (lossOp S + Fee.d • C₁) := by
  refine le_trans ?_ (add_le_add le_rfl (smul_le_smul_of_nonneg_left
    (add_le_add (loss_lower S) le_rfl) half_price))
  apply le_of_eq
  unfold chargeOp remainderOp a₁ b₁
  module

/-- Apply the operator deduction under the trace against a positive input (eq:returnflow). -/
theorem deduction_trace {X : Op ι} (h : 0 ≤ X) :
    tr (chargeOp m*X) ≤ tr (remainderOp m*X) +
      (lam/2)*(tr (lossOp S*X) + Fee.d*tr (C₁*X)) := by
  refine (bound_left (deduction m) h).trans_eq ?_
  simp only [Matrix.add_mul,Matrix.smul_mul,tr_add,tr_smul]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costscaleprice.tex, costbatch.tex. The two primary
deductions and the opposite-player credit for the current hashed batch. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder
variable (v : ι × κ → ℂ)
open Curve Real
variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
open Fee Hash

/-- Mean charge evaluated on the propagated residual inputs (sec:scaleprice). -/
def charged :=
  (post v M N n (chargeOp m)+post (reverse v) N M m (chargeOp n))/2

/-- Pay for the mean charge using the actual point and batch losses (sec:scaleprice). -/
theorem charge_price (bound : mBar v e M N + Fee.d*cBar v e M N + credit*vBar v e M N ≤
    qP*(2*e.rawP M N v) + (qJ/2)*(2*e.rawJ M N v)) :
    charged v M N m n ≤
    Bill.total (e.rawP M N v) (e.rawJ M N v) (vW v M N m n) (err₂ v m n) := by
  have a :
      post v M N n (chargeOp m) ≤ post v M N n (remainderOp m) +
        (lam/2)*(post v M N n (lossOp (S₁)) + Fee.d*post v M N n V₁) :=
    deduction_trace m (tau_pos _ (residual_pos v n))
  have b :
      post (reverse v) N M m (chargeOp n) ≤ post (reverse v) N M m (remainderOp n) +
        (lam/2)*(post (reverse v) N M m (lossOp (S₂)) + Fee.d*post (reverse v) N M m V₂) :=
    deduction_trace n (tau_pos _ (residual_pos _ m))
  have u := mul_le_mul_of_nonneg_left ((decrease v M N m n).trans bound) half_price
  unfold postM postC at u
  rw [charged,Bill.total]
  linarith only [a,b,u,remainder_price v M N m n]

end Grove
end MIPStar.GapFormal.Dim17
end
