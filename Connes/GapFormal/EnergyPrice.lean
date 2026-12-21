import Connes.GapFormal.MeanLeakage
import Connes.GapFormal.RightEnergy

/-! Dinur/paper/costrest.tex, costenergy.tex eq:resenergy. The
directional variance pays for using a common right action at a point. -/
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

section
variable [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

/-- Energy of the mean pinching on the real space of Hermitian matrices. -/
def energy (X : Op ι) := tr (X*X) - tr (X*D S X)

variable {Y : Matrix κ ι ℂ} (p : Polar Y)

omit [DecidableEq κ] in
/-- Rewrite the squared norm of a matrix action as a trace. -/
lemma effect_square (Y : Matrix κ ι ℂ) {U : Op ι} (h : Uᴴ = U) :
    sqF (Y*U) = tr (U*1*U*(Yᴴ*Y)) := by
  rw [sqF,dot,conjTranspose_mul,h,Matrix.mul_one,← Matrix.mul_assoc,cycle]
  simp only [Matrix.mul_assoc]

omit [DecidableEq κ] in
/-- Use the common opposite action and pay for the directional variance. -/
lemma common_energy (V : Point F → F → Op κ) (h : ∀ z a, (V z a)ᴴ = V z a) :
    energy S p.X ≤ tr (C₁*(Yᴴ*Y)) +
      (Pts).E (fun z => ∑ a, sqF (Y*(S.M z).E a - V z a*Y)) := by
  have d : tr (p.X*L S p.X) ≤ tr (p.X*D S p.X) :=
    bound_right (compare_channels S _ p.pos) p.pos
  have g : tr (L S 1*(Yᴴ*Y)) - tr (p.X*L S p.X) ≤
      (Pts).E (fun z => ∑ a, sqF (Y*(S.M z).E a - V z a*Y)) := by
    simp only [L,← m_right,← m_left,mixed_trace,Matrix.sum_mul,Matrix.mul_sum,
      tr_sum,← Draw.sub,← sum_sub_distrib]
    refine Draw.mono _ fun z => sum_le_sum fun a _ => ?_
    have q := p.right_energy (mean_star S z a) (h z a)
    rw [effect_square Y (mean_star S z a)] at q
    simpa only [Matrix.mul_assoc] using q
  rw [L_one,Matrix.sub_mul,Matrix.one_mul,tr_sub] at g
  rw [energy,p.gram]
  linarith only [g,d]

end

/-! Dinur/paper/costrest.tex, compressed action with the Grove W.
Use the coefficient matrix after applying the opposite square root (sec:inspect). -/
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

section

/-- Transpose the opposite action compressed by the residual square root. -/
def shift (Y : Op κ) := (RW*Y*RW)ᵀ

omit [DecidableEq ι] in
/-- Compressed transpose preserves Hermitian symmetry. -/
lemma shift_star {Y : Op κ} (h : Yᴴ = Y) : (shift n Y)ᴴ = shift n Y := by
  have a : (RW*Y*RW)ᴴ = RW*Y*RW := by
    rw [conjTranspose_mul,conjTranspose_mul,root_star,h,Matrix.mul_assoc]
  exact congrArg Matrix.transpose a

/-- Right action on a vector multiplies its coefficient matrix by the transpose. -/
lemma rect_right (Y : Op κ) : rect ((BR).op Y *ᵥ v) = rect v * Yᵀ := by
  change rect (((1:Op ι) ⊗ₖ Y) *ᵥ v) = _
  rw [rect_mul,Matrix.one_mul]

/-- Left action on a vector multiplies its coefficient matrix on the left. -/
lemma rect_left (X : Op ι) : rect ((AL).op X *ᵥ v) = X * rect v := by
  change rect ((X ⊗ₖ (1:Op κ)) *ᵥ v) = _
  rw [rect_mul,transpose_one,Matrix.mul_one]

/-- Difference of the two players' lifted actions on the input. -/
def defect (X : Op ι) (Y : Op κ) := ((AL).op X - (BR).op Y) *ᵥ v
/-- Correction from the retained part of the opposite effect. -/
def extra (Y : Op κ) := (BR).op (RW*Y*n.N) *ᵥ v

/-- Split the compressed action error into the weighted difference and correction. -/
lemma split_shift {X : Op ι} {Y : Op κ} (e : Xᴴ = X) (h : Yᴴ = Y) :
    sqF (YT*X-shift n Y*YT) =
      N₂ ((BR).op RW *ᵥ defect v X Y + extra v n Y) := by
  rw [← adj,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_mul,
    shift_star n h,e]
  let u := (BR).op RW *ᵥ v
  have a : rect v*RWᵀ = rect u := (rect_right v _).symm
  rw [a,conjTranspose_conjTranspose,shift,← rect_right,← rect_left,← rect_sub,rect_sq]
  apply congrArg
  have g : RW*Y*n.W = RW*Y-RW*Y*n.N := by
    change RW*Y*(1-n.N) = _
    rw [Matrix.mul_sub,Matrix.mul_one]
  unfold u defect extra
  rw [mulVec_mulVec,(Actor.apart X RW).eq,mulVec_mulVec,← map_mul,
    Matrix.mul_assoc _ RW RW,root_sq,g,map_sub,
    sub_mulVec,sub_mulVec,mulVec_sub,mulVec_mulVec,mulVec_mulVec,← map_mul]
  abel

end

/-! Dinur/paper/costgrove.tex, costrest.tex. Exact mean-square
cost of the second summand for the compressed action (sec:grove). -/

/-- Compute a squared right action by pairing with its Gram operator. -/
lemma right_sq (Y : Op κ) :
    N₂ ((BR).op Y *ᵥ v) = pair v 1 (Bridge.gram Y) := by
  change N₂ (((1:Op ι) ⊗ₖ Y) *ᵥ v) = _
  rw [sq_factor,Bridge.gram,conjTranspose_one,Matrix.mul_one]

/-- The residual square root is contractive. -/
lemma root_drop : N₂ ((BR).op RW *ᵥ v) ≤ N₂ v := by
  rw [right_sq,Bridge.gram,root_star,root_sq]
  exact (pair_le_r v zero_le_one n.W_le).trans_eq (pair_one v)

/-- Compute the squared norm of the correction by a local sandwich. -/
lemma extra_sq {Y : Op κ} (h : Yᴴ = Y) :
    N₂ (extra v n Y) = pair v 1 (n.N*(Y*n.W*Y)*n.N) := by
  rw [extra,right_sq,Bridge.gram,conjTranspose_mul,conjTranspose_mul,
    n.N_pos.posSemidef.isHermitian.eq,h,root_star]
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc RW RW,root_sq]

/-- Sum the corrections to obtain the compressed action cost. -/
theorem extra_cost :
    (Pts).E (fun z => ∑ a, N₂ (extra v n ((R.M z).E a))) =
      pair v 1 n.compressed := by
  simp only [extra_sq v n (mean_star R _ _),Player.compressed,L,← m_left,← m_right,
    Matrix.mul_sum,Matrix.sum_mul,pair_mix_r,pair_sum_r,Draw.E]

/-- The compressed action cost is nonnegative. -/
lemma compressed_nn : 0 ≤ pair v 1 n.compressed := by
  rw [← extra_cost]
  exact Draw.nn _ fun z => sum_nonneg fun a _ => sq_nonnegative _

end

/-! Dinur/paper/costrest.tex. Directional deviations are removed
before summing the two contributions to the residual energy (sec:inspect). -/
section
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)
local notation "Aₓ" => (primary (S₁))
local notation "Bₓ" => (primary (S₂))

/-- Evaluate the squared difference of lifted actions on a vector. -/
lemma defect_square (X : Op ι) (Y : Op κ) (h : 0 ≤ X) (k : 0 ≤ Y) :
    ip v (((AL).op X - (BR).op Y)^2 *ᵥ v) = N₂ (defect v X Y) := by
  exact form_sq (by rw [conjTranspose_sub,
    ((AL).positive h).posSemidef.isHermitian.eq,((BR).positive k).posSemidef.isHermitian.eq]) v

/-- Sum the individual squared differences to obtain the mean point discrepancy. -/
theorem defect_cost :
    (Pts).E (fun z => ∑ a, N₂ (defect v (Aₓ z a) (Bₓ z a))) =
      gapCost v (S₁) (S₂) := by
  simp only [gapCost,meanGap,m_ip,sum_mulVec,ip_sum_r]
  refine Draw.cong _ fun z => sum_congr rfl fun a _ => ?_
  exact (defect_square v _ _ (((S₁).M z).posSemidef a).nonneg
    (((S₂).M z).posSemidef a).nonneg).symm

/-- Mean squared error under the compressed opposite action. -/
def priceY :=
  (Pts).E (fun z => ∑ a, sqF (YT*(Aₓ z a) - shift n (Bₓ z a)*YT))

/-- Bound the compressed error by adding the two root costs. -/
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

end

/-! The actual square root
of the residual state and its one-orientation energy estimate (sec:grove). -/
section
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))
open Real
local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)

/-- Square root of the marginal weighted by Grove's W. -/
def base := (polar YT).X

/-- The polar factor used for the residual state is positive. -/
lemma base_pos : 0 ≤ base v n := (polar YT).pos

/-- The polar factor squares to the residual density. -/
lemma base_sq : base v n * base v n = residual v n := by
  rw [base,(polar YT).gram,conjTranspose_conjTranspose]
  exact residual_gram v n

/-- Squared trace mass of the factor equals the residual pairing. -/
lemma base_mass : tr (base v n * base v n) = pair v 1 n.W := by
  rw [base_sq,residual_mass]

end Grove
namespace Grove
open HS Channel Wire Leakage Decoder Real Curve
variable {A F ι κ : Type} [Fintype A] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
variable (v : ι × κ → ℂ)

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

local notation "RW" => (root n.W_pos)
local notation "YT" => ((rect v * RWᵀ)ᴴ)
local notation "Aₓ" => (primary (S₁))
local notation "Bₓ" => (primary (S₂))

/-- Bound the residual energy in one orientation. -/
theorem energy_bound :
    energy (S₁) (base v n) ≤ pair v V₁ n.W +
      (√(gapCost v (S₁) (S₂)) + √(pair v 1 n.compressed))^2 := by
  have a := common_energy (S₁) (polar YT)
    (fun z i => shift n (Bₓ z i)) (fun z i => shift_star n (mean_star _ z i))
  rw [conjTranspose_conjTranspose,residual_gram,residual,weighted_trace] at a
  exact a.trans (add_le_add le_rfl (shift_triangle v M N n))

end

/-! Dinur/paper/costscaleprice.tex joint cost. Average the two
orientations before charging for any compression of the opposite side (sec:scaleprice). -/
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
local notation "S₁" => (scan e M)
local notation "S₂" => (scan e N)
local notation "V₁" => (Channel.variance (primary (S₁)))
local notation "V₂" => (Channel.variance (primary (S₂)))

/-- Mean residual energy over both orientations. -/
def energy₂ :=
  (energy (S₁) (base v n) + energy (S₂) (base (reverse v) m))/2

/-- The oriented budget dominates the point discrepancy. -/
lemma gap_work : gapCost v (S₁) (S₂) ≤ work v M N m :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (pair_nn v m.N_pos (Player.primary_pos _)))

/-- The averaged budget after subtracting residual variance is nonnegative. -/
lemma nonneg_work : 0 ≤ 2*e.rawP M N v-2*vW v M N m n := by
  rw [← active_split]
  exact div_nonneg (add_nonneg (work_nn ..) (work_nn ..)) (by norm_num)

/-- Bound energy using residual variance, ordinary loss and prediction error. -/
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
end MIPStar.GapFormal.ScalePrice
