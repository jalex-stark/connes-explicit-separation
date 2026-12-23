import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! Dinur/paper/costgrove.tex, opposite mean. A completed square
handles the inverse comparison also when the smaller operand is singular. -/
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
variable {D Y X : Op ι}
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
namespace Player
variable (m : Player S f)
open BridgeLift

/-- The spectral reciprocal is an inverse of the dual (sec:grove). -/
lemma inverse_Z : m.invZ*m.Z = 1 := by
  let d : ℝ → ℝ := fun x => 1/x
  have h : fc m.Z_pos d * fc m.Z_pos id = 1 := by
    rw [← map_mul,← map_one (fc m.Z_pos)]
    change act m.Z_pos ((d*id) ∘ eig m.Z_pos) = act m.Z_pos 1
    apply congrArg
    funext i
    change 1/eig m.Z_pos i*eig m.Z_pos i = 1
    exact div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (by norm_num) (m.eigen_lower i)))
  rw [fc_id] at h
  exact h

/-- Bound the prediction sandwich of the residual by the prediction failure product (sec:grove). -/
theorem compression (a : A) :
    prediction S f a * m.W * prediction S f a ≤ missLabel S f a * prediction S f a := by
  have h := compress_order (prediction_pos S f a)
    (show prediction S f a ≤ m.Z from m.lower (some a))
    (show m.invZᴴ = m.invZ from fc_herm _ _) (by rw [inverse_Z,Matrix.one_mul])
  refine (sandwich_le m.inverse_cap
    (prediction_pos S f a).posSemidef.isHermitian.eq).trans ?_
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,missLabel,Matrix.sub_mul,Matrix.one_mul]
  exact sub_le_sub h le_rfl

end Player
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex. The successful and failure cases
in the estimate for N ℒ(W) N on the opposite side. -/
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
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))
namespace Player
variable (m : Player S f)

/-- Insert the matching prediction on both sides of the retained effect (sec:grove). -/
lemma insert (a : A) :
    prediction S f a * m.N * prediction S f a ≤ L S m.N := by
  refine (weighted_jensen (Pts) (matchAt S f a)
    (fun z => mean_star S z (f a z)) m.N_pos).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun i => (S.M z).E i * m.N * (S.M z).E i)
    (fun i _ => self_nn m.N_pos (mean_star S z i)) (mem_univ (f a z))

/-- Bound the mean channel applied to the residual by the failure quadratic (sec:grove). -/
lemma action (a : A) : L S m.W ≤ quadratic (missLabel S f a) := by
  rw [W,L_sub]
  refine (sub_le_sub (L_upper S) (m.insert a)).trans ?_
  have e := m.compression a
  unfold W missLabel at e
  rw [Matrix.mul_sub (prediction S f a),Matrix.mul_one,Matrix.sub_mul,
    Matrix.sub_mul,Matrix.one_mul] at e
  rw [quadratic,missLabel,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  refine sub_nonneg.mp ?_
  exact (sub_nonneg.mpr e).trans_eq (by module)

/-- Charge the compressed residual action to four times the label failure (sec:grove). -/
theorem paid_success (a : A) :
    m.N*L S m.W*m.N ≤ (4:ℝ) • missLabel S f a := by
  refine (sandwich_le (m.action a) m.N_pos.posSemidef.isHermitian.eq).trans ?_
  have g := four (m.H_pos.trans (m.H_le a)) m.W_pos
    (m.W_failure.trans (m.stop.trans (smul_le_smul_of_nonneg_left (m.H_le a) (by norm_num))))
  rwa [W,sub_sub_cancel] at g

/-- Bound the compressed residual action by total physical success (sec:grove). -/
theorem paid_failure : m.N*L S m.W*m.N ≤ m.good := by
  have g := (L_mono S m.W_le).trans (L_upper S)
  refine (sandwich_le g m.N_pos.posSemidef.isHermitian.eq).trans ?_
  rw [Matrix.mul_one,← pow_two]
  exact m.N_square

end Player
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex. Tensor symmetry and the cubic
orientation comparison applied to the two dual operators. -/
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
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

/-- Control the mixed cubic moment by two neighboring moments (sec:grove). -/
lemma cubic {X : Op ι} {Y : Op κ} (h : 0 ≤ X) (k : 0 ≤ Y) :
    pair v (X^2) Y + pair v (X^2) Y ≤ pair v (X^2*X) 1 + pair v X (Y^2) := by
  let l := (AL).op X
  let r := (BR).op Y
  have he : (l-r)ᴴ = l-r := by
    rw [conjTranspose_sub,((AL).positive h).posSemidef.isHermitian.eq,
      ((BR).positive k).posSemidef.isHermitian.eq]
  have d := ip_pos (self_nn ((AL).positive h) he) v
  have a : (l-r)*l*(l-r) = (AL).op (X^2*X)*(BR).op 1 -
      (AL).op (X^2)*(BR).op Y - (AL).op (X^2)*(BR).op Y +
      (AL).op X*(BR).op (Y^2) := by
    have c : r*l = l*r := (Actor.apart X Y).eq.symm
    rw [map_mul,map_pow,map_pow,map_one,Matrix.mul_one,pow_two,pow_two,
      Matrix.sub_mul,c,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc l r l,c]
    simp only [Matrix.mul_assoc,l,r]
    abel
  rw [a,add_mulVec,sub_mulVec,sub_mulVec,ip_add_r,ip_sub_r,ip_sub_r,
    apart_pair,apart_pair,apart_pair] at d
  linarith only [d]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex. The unsuccessful part of a
successful label is the pairing with the opposite mean mismatch. -/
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

/-- Cost of a successful label disagreeing with the opposite point readout (sec:grove). -/
def badPred (R : Scan F κ) := ∑ a, pair v (m.success a) (missLabel R f a)

/-- Mean prediction error over both orientations (sec:grove). -/
def err₂ := (badPred v m R + badPred (reverse v) n S)/2

/-- Mean physical failure over both players (sec:grove). -/
def fail₂ := (pair v m.failure 1 + pair v 1 n.failure)/2

/-- Mean residual over both players (sec:grove). -/
def res₂ := (pair v m.W 1 + pair v 1 n.W)/2

/-- The successful label disagreement cost is nonnegative (sec:grove). -/
lemma bad_pos (R : Scan F κ) : 0 ≤ badPred v m R :=
  sum_nonneg fun a _ => pair_nn v (m.success_pos a) (sub_nonneg.mpr (prediction_cap R f a))

include n in
/-- The opposite dual deficit paired with success is paid by disagreement (sec:grove). -/
lemma cross : pair v m.good n.H ≤ badPred v m R := by
  rw [Player.good,pair_sum_l]
  exact sum_le_sum fun a _ => pair_le_r v (m.success_pos a) (n.H_le a)

/-- Compare the local fallback action to the opposite dual (sec:grove). -/
lemma fallback_cross :
    pair v (m.T₀*m.Z) 1 ≤ pair v m.T₀ n.Z := by
  have q := pair_le_r v m.t0_pos n.fallback
  rw [m.fallback_action,pair_smul_l,← pair_smul_r]
  exact q

/-- Charge both local cubic terms to the two opposite deficits (sec:grove). -/
theorem orientation :
    pair v (m.good*m.H) 1 + pair v 1 (n.good*n.H) ≤
      pair v m.good n.H + pair v m.H n.good := by
  have e := cubic v m.Z_pos n.Z_pos
  have d := cubic (reverse v) n.Z_pos m.Z_pos
  have p := fallback_cross v m n
  have q := fallback_cross (reverse v) n m
  simp only [flip_pair] at d q
  have g : m.good = m.Z^2-(1/4:ℝ) • m.T₀ := eq_sub_of_add_eq m.square.symm
  have h : n.good = n.Z^2-(1/4:ℝ) • n.T₀ := eq_sub_of_add_eq n.square.symm
  simp only [g,h,Player.H,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    pair_sub_l,pair_sub_r,pair_smul_l,pair_smul_r]
  linarith only [e,d,p,q]

/-- Bound physical failure by the residual and the prediction error correction (sec:grove). -/
theorem failure_price : fail₂ v m n ≤ res₂ v m n + 106/100*err₂ v m n := by
  have a := pair_le_l v m.excess (zero_le_one (α:=Op κ))
  have b := pair_le_r v (zero_le_one (α:=Op ι)) n.excess
  have c := cross v m n
  have d := cross (reverse v) n m
  rw [flip_pair] at d
  rw [pair_sub_l,pair_smul_l] at a
  rw [pair_sub_r,pair_smul_r] at b
  unfold fail₂ res₂ err₂
  linarith only [a,b,c,d,orientation v m n]

/-- Sandwich the residual channel output by the retained effect (sec:grove). -/
def Player.compressed {S : Scan F ι} (l : Player S f) := l.N*L S l.W*l.N

/-- Mean cost of the two compressed actions (sec:grove). -/
def compression₂ := (pair v 1 n.compressed + pair v m.compressed 1)/2

/-- Pay for one compressed action using prediction errors in both orientations (sec:grove). -/
theorem charge_opposite :
    pair v 1 n.compressed ≤ 4*badPred v m R + 2*badPred (reverse v) n S := by
  have a : pair v m.good n.compressed ≤ 4*badPred v m R := by
    rw [Player.good,pair_sum_l,badPred,Finset.mul_sum]
    refine sum_le_sum fun g _ => ?_
    rw [← pair_smul_r]
    exact pair_le_r v (m.success_pos g) (n.paid_success g)
  have c := cross (reverse v) n m
  rw [flip_pair] at c
  have b := (pair_le_r v m.failure_pos n.paid_failure).trans (pair_le_l v m.stop n.good_pos)
  rw [Player.failure,pair_sub_l,pair_smul_l] at b
  unfold Player.compressed at *
  linarith only [a,b,c]

/-- The mean compressed cost is at most six times the prediction error (sec:grove). -/
theorem mass_price : compression₂ v m n ≤ 6*err₂ v m n := by
  have a := charge_opposite v m n
  have b := charge_opposite (reverse v) n m
  rw [flip_pair,show reverse (reverse v) = v from rfl] at b
  unfold compression₂ err₂
  linarith only [a,b]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. Transpose the centered
incidence estimate to average point data over an announced line. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Point at a given parameter on a line in the chosen chart (eq:cutoff). -/
def point (w : Line F) (t : F) := c.symm (run w t)

/-- Average a scalar point function along a line (eq:cutoff). -/
def along (f : Point F → ℝ) (w : Line F) := (Par).E fun t => f (point c w t)

/-- A uniform line and parameter give a uniform point (eq:cutoff). -/
lemma points (f : Point F → ℝ) :
    (Lns).E (fun w => (Par).E (fun t => f (point c w t))) = (Pts).E f := by
  simpa only [point,Draw.const] using (through_E c (fun x _ => f x)).symm

/-- Point and line averaging are adjoint for the uniform laws (eq:cutoff). -/
lemma adjoint (f : Point F → ℝ) (g : Line F → ℝ) :
    (Pts).E (fun x => f x*atPoint c g x) = (Lns).E fun w => along c f w*g w := by
  simpa only [point,atPoint,along,Draw.scale,Draw.scale'] using
    through_E c (fun x w => f x*g w)

/-- Pointwise averaging of incident lines preserves the overall mean (eq:cutoff). -/
lemma passed (g : Line F → ℝ) : (Pts).E (atPoint c g) = (Lns).E g := by
  conv_rhs => rw [← marginal c,Draw.bind_E]
  rfl

/-- Express line mean variance by a point and incidence covariance (eq:cutoff). -/
lemma covariance (f : Point F → ℝ) :
    (Pts).E (fun x => f x*atPoint c (along c f) x) -
    (Pts).E f*(Pts).E (atPoint c (along c f)) = Moving.variance (Lns) (along c f) := by
  rw [adjoint,passed,Moving.variance,show (Lns).E (along c f) = (Pts).E f from points c f]
  simp only [pow_two]
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Transfer the centered incidence bound to line averages (eq:cutoff). -/
theorem along_bound (f : Point F → ℝ) :
    Moving.variance (Lns) (along c f) ≤ W.s₀ * Moving.variance (Pts) f := by
  have s : 0 < W.s₀ := by norm_num [W.s₀]
  have e := Curve.young (Pts) f (atPoint c (along c f)) s
  rw [covariance] at e
  have k := mul_le_mul_of_nonneg_left (line_bound c q (along c f)) (inv_nonneg.mpr s.le)
  rw [← mul_assoc,inv_mul_cancel₀ s.ne',one_mul] at k
  linarith only [e,k,le_abs_self (Moving.variance (Lns) (along c f))]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex. The sharp centered incidence
estimate for vector arrays, in terms of the within-line variance. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Mean vector along a line (sec:label). -/
def meanLine (f : Point F → ι → ℂ) (w : Line F) := (Par).mean fun t => f (point c w t)

omit [Fintype ι] in
/-- The mean of line means is the uniform point mean (sec:label). -/
lemma mean_line (f : Point F → ι → ℂ) : (Lns).mean (meanLine c f) = (Pts).mean f := by
  funext i
  apply Complex.ext
  · simp only [meanLine,(mean_coords ..).1]
    exact points c (fun x => (f x i).re)
  · simp only [meanLine,(mean_coords ..).2]
    exact points c (fun x => (f x i).im)

/-- Split point variance into between-line and within-line components (sec:label). -/
lemma variance_split (f : Point F → ι → ℂ) :
    var (Pts) f = var (Lns) (meanLine c f) +
      (Lns).E (fun w => var (Par) (fun t => f (point c w t))) := by
  simp only [var,mean_line,Draw.sub,points c (fun x => N₂ (f x))]
  unfold meanLine
  abel
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Apply the scalar incidence bound to a vector array (sec:label). -/
theorem vector_along (f : Point F → ι → ℂ) :
    var (Lns) (meanLine c f) ≤ W.s₀*var (Pts) f := by
  simp only [var_coords,Finset.mul_sum,mul_add,meanLine,(mean_coords ..).1,(mean_coords ..).2]
  exact sum_le_sum fun i _ => add_le_add
    (along_bound c q fun x => (f x i).re) (along_bound c q fun x => (f x i).im)

/-- Bound variation of line means by the mean within-line variance (sec:label). -/
theorem centered_along (f : Point F → ι → ℂ) :
    √(var (Lns) (meanLine c f)) ≤
    ratio * √((Lns).E (fun w => var (Par) (fun t => f (point c w t)))) := by
  have a := vector_along c q f
  rw [variance_split c f] at a
  unfold ratio
  rw [← sqrt_mul (by norm_num [W.s₀] : 0 ≤ W.s₀/(1-W.s₀)),div_mul_eq_mul_div]
  apply sqrt_le_sqrt
  rw [le_div_iff₀ (by norm_num [W.s₀])]
  linarith only [a]

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costgrove.tex eq:largeractive and costdecode.tex
eq:cutoff. Move a point function to a nearby incidence function. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve
variable [Field F] (c : Chart F)
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)
variable (f : Point F → ι → ℂ) (Y : Line F → F → ι → ℂ)

/-- Mean squared distance of a point array from a line and parameter array (eq:largeractive). -/
def dist := (Lns).E (fun w => (Par).E (fun t => N₂ (f (point c w t)-Y w t)))

/-- Average variance over parameters within each line (eq:largeractive). -/
def within := (Lns).E (fun w => var (Par) (Y w))

/-- Variance across the parameter means of the lines (eq:largeractive). -/
def between := var (Lns) (fun w => (Par).mean (Y w))

/-- The mean squared distance is nonnegative (eq:largeractive). -/
lemma dist_nn : 0 ≤ dist c f Y := Draw.nn _ fun _ => Draw.nn _ fun _ => sq_nonnegative _

/-- The between-line variance is nonnegative (eq:largeractive). -/
lemma between_nn : 0 ≤ between Y := var_nn _ _
variable [CharP F 2] (q : Fintype.card F = 2^18)
include q

/-- Control the line averages of a point function using a nearby array (eq:largeractive). -/
lemma point_motion :
    √(var (Lns) (meanLine c f)) ≤ ratio*(√(dist c f Y)+√(within Y)) := by
  refine (centered_along c q f).trans (mul_le_mul_of_nonneg_left ?_ ratio_nn)
  exact (Lns).lift_add (fun w => move_var (Par) (fun t => f (point c w t)) (Y w))
    (fun _ => Draw.nn _ fun _ => sq_nonnegative _) (fun _ => var_nn _ _)

/-- Bound the variation of the nearby line means using incidence (eq:largeractive). -/
theorem line_motion :
    √(between Y) ≤ (1+ratio)*√(dist c f Y)+ratio*√(within Y) := by
  have g := move_var (Lns) (fun w => (Par).mean (Y w)) (meanLine c f)
  refine (g.trans (add_le_add (sqrt_le_sqrt (y:=dist c f Y) ?_)
    (point_motion c f Y q))).trans_eq (by ring)
  refine (Lns).mono fun w => ?_
  rw [Stack.flip_sub,meanLine,← mean_diff]
  exact Draw.jensen _ _

end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex eq:cutoff. One line measurement
and its family of commuting scalar matches over the hidden parameter. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Per full answer, the report is either identical or matches on a fraction at most h of the
parameters (eq:cutoff). -/
structure Gate (A B ι : Type) [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] where
  p : Draw A
  Q : Projectors B ι
  hit : A → B → Bool
  few : ∀ b, rate p (fun a => hit a b) ≤ h ∨ rate p (fun a => hit a b) = 1

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι)

/-- Probability of matching a fixed line answer (eq:cutoff). -/
def prob (b : B) := rate d.p (fun a => d.hit a b)

/-- Projector onto line answers matching at a given parameter (eq:cutoff). -/
def test (a : A) := BridgeWalsh.select d.Q (d.hit a)

/-- Mean match operator on a line (eq:cutoff). -/
def M := mix d.p.w d.test

/-- Mean mismatch operator on a line (eq:cutoff). -/
def J := 1-d.M

/-- Mismatch cost on a vector (eq:cutoff). -/
def bad (u : ι → ℂ) := ip u (d.J *ᵥ u)

/-- Each parameter test is an orthogonal projector (eq:cutoff). -/
lemma orth (a : A) : Orth (d.test a) :=
  ⟨select_star d.Q (d.hit a),select_proj d.Q (d.hit a)⟩

/-- The mean match is positive (eq:cutoff). -/
lemma M_pos : 0 ≤ d.M := mix_nn d.p.pos _ fun a => proj_pos (d.orth a)

/-- The mean match is at most the identity (eq:cutoff). -/
lemma M_le : d.M ≤ 1 := mix_le d.p.pos d.p.total _ fun a => proj_le (d.orth a)

/-- The mean mismatch is positive (eq:cutoff). -/
lemma J_pos : 0 ≤ d.J := sub_nonneg.mpr d.M_le

/-- The mean mismatch is at most the identity (eq:cutoff). -/
lemma J_le : d.J ≤ 1 := sub_le_self _ d.M_pos

/-- Mismatch cost is nonnegative (eq:cutoff). -/
lemma bad_nn (u : ι → ℂ) : 0 ≤ d.bad u := ip_pos d.J_pos _

/-- Mismatch cost is at most the squared norm (eq:cutoff). -/
lemma bad_le (u : ι → ℂ) : d.bad u ≤ N₂ u :=
  (to_forms d.J_le u).trans_eq (by rw [one_mulVec,ip_self])

/-- The mean match acts on each answer projector by its match probability (eq:cutoff). -/
lemma apply_Q (b : B) : d.M*d.Q.E b = d.prob b • d.Q.E b := by
  rw [M,← m_right,prob,rate,← m_point]
  refine m_cong _ fun a => ?_
  rw [test,select_apply]
  split <;> simp

/-- The same action holds with the answer projector on the left (eq:cutoff). -/
lemma Q_M (b : B) : d.Q.E b*d.M = d.prob b • d.Q.E b := by
  have e := congrArg Matrix.conjTranspose (d.apply_Q b)
  simpa only [conjTranspose_mul,(d.Q.pos b).posSemidef.isHermitian.eq,
    d.M_pos.posSemidef.isHermitian.eq,conjTranspose_smul,star_trivial] using e

/-- Every match probability is nonnegative (eq:cutoff). -/
lemma prob_nn (b : B) : 0 ≤ d.prob b := by
  unfold prob rate
  exact d.p.nn fun a => by split <;> simp

/-- Every match probability is at most one (eq:cutoff). -/
lemma prob_le (b : B) : d.prob b ≤ 1 := by
  rw [prob,rate]
  exact (d.p.mono (g:=fun _ => (1:ℝ)) fun a => by split <;> simp).trans_eq (d.p.const _)

/-- Expand mismatch cost in the line answer subspaces (eq:cutoff). -/
lemma bad_eq (u : ι → ℂ) :
    d.bad u = ∑ b, (1-d.prob b)*N₂ (d.Q.E b *ᵥ u) := by
  have e : d.J = ∑ b, (1-d.prob b) • d.Q.E b := by
    conv_lhs => rw [← Matrix.mul_one d.J,← d.Q.sum,Matrix.mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [J,Matrix.sub_mul,Matrix.one_mul,apply_Q,sub_smul,one_smul]
  simp only [bad,e,sum_mulVec,ip_sum_r,smul_mulVec,ip_smul_r,ScalePrice.Leakage.energy u (HS.orth _ _)]

end Gate
end Grove
end MIPStar.GapFormal.Dim17
end

/-! Dinur/paper/costdecode.tex. Spectral gap for the conditional
line match and the within-line variance. -/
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
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u v : ι → ℂ)

/-- Resolve the mean vector into the individual answer spaces (sec:label). -/
lemma on_mean (b : B) :
    d.Q.E b *ᵥ (d.M *ᵥ u) = d.prob b • (d.Q.E b *ᵥ u) := by
  rw [mulVec_mulVec,Q_M,smul_mulVec]

/-- Applying the mean match reduces mismatch by the squared cutoff (sec:label). -/
lemma missed_mean : d.bad (d.M *ᵥ u) ≤ h^2*d.bad u := by
  simp only [bad_eq,on_mean,sq_scale,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with e|e
  · rw [← mul_assoc,← mul_assoc,mul_comm (h^2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (d.prob_nn b) e 2)
        (sub_nonneg.mpr (d.prob_le b))) (sq_nonnegative _)
  · simp [e]

/-- Expand the acceptance form by answer probabilities (sec:label). -/
lemma accepted :
    ip u (d.M *ᵥ u) = ∑ b, d.prob b*N₂ (d.Q.E b *ᵥ u) := by
  have e := d.bad_eq u
  rw [bad,J,sub_mulVec,one_mulVec,ip_sub_r,ip_self] at e
  simp only [sub_mul,one_mul,sum_sub_distrib,Leakage.resolve] at e
  linarith only [e]

/-- Vector obtained by testing one sampled parameter (sec:label). -/
def sampled (a : A) := d.test a *ᵥ u

/-- The mean of the tested vectors is the mean operator applied to the input (sec:label). -/
lemma expected : d.p.mean (d.sampled u) = d.M *ᵥ u := (apply_mix ..).symm

/-- The within-line variance costs at most the cutoff times mismatch (sec:label). -/
lemma sampled_var : var d.p (d.sampled u) ≤ h*d.bad u := by
  have e : d.p.E (fun a => N₂ (d.sampled u a)) = ip u (d.M *ᵥ u) := by
    simp only [M,m_ip,sampled,ScalePrice.Leakage.energy u (d.orth _)]
  rw [var,e,expected,accepted,← Leakage.resolve d.Q (d.M *ᵥ u),bad_eq]
  simp only [on_mean,sq_scale,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [← sub_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonnegative _)
  rcases (show d.prob b ≤ h ∨ d.prob b = 1 from d.few b) with k|k
  · nlinarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr (d.prob_le b))]
  · simp [k]

end Gate
end Grove
end MIPStar.GapFormal.Dim17
end
