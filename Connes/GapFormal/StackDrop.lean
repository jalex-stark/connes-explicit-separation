import Connes.GapFormal.ActiveCloud

/-! Dinur/paper/costdirections.tex and costdecode.tex. Exactly the
degree-14 dichotomy for legal labels under the chosen chart (sec:directions). -/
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

section
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
open Curve

variable [Field F] (c : Chart F)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

variable [DecidableEq F]

/-- Incidence data and the dichotomy between perfect and sparse label matches. -/
structure Design (e : Geometry F) (f : A → Point F → F) : Prop where
  lines : e.lines = through c
  rare : ∀ a w b,
    let x := fun t => point c w t
    let p := rate (Draw.uniform F) (fun t => decide (e.scalar (x t) b = f a (x t)))
    p ≤ h ∨ p = 1

open Codes
variable (b : Bundle F) (s : Fin 18 ↪ F)

/-- Read the point prediction from a successful legal label. -/
def report (a : Label F) := reading s (some a)

/-- The actual chart and line protocol satisfy the match dichotomy. -/
theorem design (q : Fintype.card F = 2^18) :
    Design (chart s) (b.geometry s) (report s) := by
  refine ⟨rfl,?_⟩
  intro a w y
  dsimp only
  have r (t : F) :
      report s a (point (chart s) w t) = evalAt (n:=14) t (answer (some a) w) := by
    rw [report,reading,point,LinearEquiv.apply_symm_apply,predicts]
  have g (t : F) :
      (b.geometry s).scalar (point (chart s) w t) y = evalAt (n:=14) t y := by
    simp only [Bundle.geometry,Codes.scalar,point,LinearEquiv.apply_symm_apply,param]
  simp only [rate,r,g,decide_eq_true_eq]
  by_cases e : y = answer (some a) w
  · right; simp only [e,if_true,Draw.const]
  left
  have z := Wire.collision 14 y (answer (some a) w) e
  rw [q] at z
  simpa only [Nat.cast_pow,Nat.cast_ofNat,show (2:ℝ)^18 = 262144 by norm_num] using z

end

/-! Dinur/paper/costgrove.tex eq:largeractive. The U and E
stack factors before acting on the shared vector. -/
section
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

section
variable [Nonempty F] {S : Scan F ι} {f : A → Point F → F}
local notation "Pts" => (Draw.uniform (Point F))

namespace Player

variable (m : Player S f)

/-- Square root factor of a label effect. -/
def U (a : A) := root (m.t1_pos a)
/-- Factor of a successful effect after applying the dual. -/
def E (a : A) := m.U a * m.Z

/-- The unweighted factor has Gram matrix equal to the label effect. -/
lemma gram_U (a : A) : Bridge.gram (m.U a) = m.T₁ a := by
  rw [Bridge.gram,U,root_star,root_sq]

/-- The weighted factor has Gram matrix equal to label success. -/
lemma gram_E (a : A) : Bridge.gram (m.E a) = m.success a := by
  rw [Bridge.gram,E,conjTranspose_mul,Z_herm,← Matrix.mul_assoc,
    Matrix.mul_assoc _ ((m.U a)ᴴ)]
  have h := m.gram_U a
  unfold Bridge.gram at h
  rw [h,success]

/-- Slackness identifies multiplication by the prediction with the weighted factor. -/
lemma U_mean (a : A) : m.U a * prediction S f a = m.E a := (m.label_action a).symm

/-- Squared dual deficit is bounded by physical failure. -/
lemma H_failure : m.H^2 ≤ m.failure := by
  have e := sq_contr m.Z_pos m.Z_le
  have a := (show m.good ≤ m.Z^2 from (le_add_of_nonneg_right
    (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m.t0_pos)).trans_eq m.square.symm).trans e
  rw [failure,H,pow_two,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
  rw [pow_two] at e
  exact sub_le_sub (sub_le_sub le_rfl a) (sub_nonneg.mpr e) |>.trans_eq (sub_zero _)

/-- Physical failure controls the sum of squared factor changes. -/
lemma gram_move :
    ∑ a, Bridge.gram (m.U a-m.E a) ≤ m.failure := by
  have e (a) : Bridge.gram (m.U a-m.E a) = m.H * m.T₁ a * m.H := by
    have k : m.U a-m.E a = m.U a * m.H := by rw [H,Matrix.mul_sub,Matrix.mul_one]; rfl
    rw [k,Bridge.gram,conjTranspose_mul,m.H_pos.posSemidef.isHermitian.eq,
      ← Matrix.mul_assoc,Matrix.mul_assoc _ ((m.U a)ᴴ)]
    exact congrArg (fun X => m.H * X * m.H) (m.gram_U a)
  simp only [e,← Matrix.sum_mul,← Matrix.mul_sum,m.sumT]
  exact (sandwich_le m.P_le m.H_pos.posSemidef.isHermitian.eq).trans
    (by rw [Matrix.mul_one,← pow_two]; exact m.H_failure)

end Player
end

/-! Dinur/paper/costdecode.tex, realization of the conditional
line arrays by the measurement on the second player (sec:label). -/
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

namespace Design

variable (a : A)

/-- Realize the conditional parameter tests using the opposite line measurement. -/
def screen (ι : Type) [Fintype ι] [DecidableEq ι] (d : Design c e f)
    (N : Instruments F κ) (a : A) : Cloud (Line F) F (Word F) (ι × κ) h where
  gate w := {
    p := (Par)
    Q := (Actor.right ι).pvm (N.line w)
    hit t b := decide (e.scalar (point c w t) b = f a (point c w t))
    few := d.rare a w }
  uniform _ := rfl

omit [Fintype A] in
/-- The sampled test equals the lifted point readout on the given line. -/
lemma single (w : Line F) (t : F) :
    ((d.screen ι N a).gate w).test t =
      (BR).op (((scan e N).P (point c w t) w).E (f a (point c w t))) := by
  simp only [screen,Gate.test,BridgeWalsh.select,Actor.pvm,scan,HS.coarse,
    BridgeHybrid.group,BridgeHybrid.part,map_sum,decide_eq_true_eq]
  exact sum_congr rfl fun b _ => by split <;> simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Exchange uniform line and parameter sampling for point and incident line sampling. -/
lemma across (c : Chart F) (G : Point F → Line F → Op ι) :
    mix (Lns).w (fun w => mix (Par).w fun t => G (point c w t) w) =
    mix (Pts).w (fun z => mix (through c z).w (G z)) := by
  ext i j
  apply Complex.ext
  · simp only [m_re]; exact (through_E c fun z w => (G z w i j).re).symm
  · simp only [m_im]; exact (through_E c fun z w => (G z w i j).im).symm

omit [Fintype A] in
/-- Averaging the line matches gives the opposite prediction effect. -/
lemma screen_mean :
    mix (Lns).w (fun w => ((d.screen ι N a).gate w).M) =
    (BR).op (prediction (scan e N) f a) := by
  change mix (Lns).w (fun w => mix (Par).w (fun t => ((d.screen ι N a).gate w).test t)) = _
  simp only [single,Actor.mix_op]
  rw [across c (G:=fun x w => ((scan e N).P x w).E (f a x))]
  simp only [prediction,scan,d.lines]
  rfl

omit [Fintype A] in
/-- The overall response is the opposite prediction applied to the vector. -/
lemma response_mean :
    (d.screen ι N a).overall v = (BR).op (prediction (scan e N) f a) *ᵥ v := by
  rw [← screen_mean d N a,apply_mix]
  rfl

omit [Fintype A] in
/-- The line mismatch cost is the pairing with opposite prediction failure. -/
lemma screen_cost :
    (d.screen ι N a).cost v = pair v 1 (missLabel (scan e N) f a) := by
  have g := m_ip (Lns) (fun w => ((d.screen ι N a).gate w).J) v v
  rw [show (d.screen ι N a).cost v = _ from g.symm]
  simp only [Gate.J,m_sub,m_const,screen_mean,missLabel]
  change _ = ip v ((BR).op (1 - prediction (scan e N) f a) *ᵥ v)
  rw [map_sub,map_one]

end Design

end

/-! Dinur/paper/costdecode.tex and costgrove.tex. Stacking over
a finite label alphabet uses counting measure, without normalization (sec:label). -/
section
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

/-- Euclidean cost bound for a finite family of real components. -/
def Costs (x : A → ℝ) (c : ℝ) := √(∑ a, (x a)^2) ≤ c

namespace Costs
variable {u v w : A → ℝ} {r s t : ℝ}

/-- Stack square roots of nonnegative components using their sum. -/
lemma root (e : ∀ a, 0 ≤ u a) : Costs (fun a => √(u a)) (√(∑ a, u a)) := by
  simp only [Costs,sq_sqrt (e _),le_refl]

/-- Bound the stacked norm by an upper bound for total squared cost. -/
lemma bound (e : ∀ a, 0 ≤ u a) (h : ∑ a, u a ≤ t) :
    Costs (fun a => √(u a)) (√t) := (root e).trans (sqrt_le_sqrt h)

/-- Add component bounds by the Euclidean triangle inequality. -/
lemma plus (e : Costs u r) (f : Costs v s) : Costs (fun a => u a + v a) (r+s) := by
  refine (sum_triangle (fun a => sq_nonneg (u a))
    (fun a => sq_nonneg (v a)) ?_).trans (add_le_add e f)
  intro a
  rw [sqrt_sq_eq_abs,sqrt_sq_eq_abs]
  exact sq_le_sq.mpr ((abs_add_le _ _).trans (le_abs_self _))

/-- Scale the stacked bound by a nonnegative factor. -/
lemma scale (e : Costs u r) (k : 0 ≤ t) : Costs (fun a => t*u a) (t*r) := by
  rw [Costs]
  simp only [mul_pow,← Finset.mul_sum,sqrt_mul (sq_nonneg _),sqrt_sq k]
  exact mul_le_mul_of_nonneg_left e k

/-- A componentwise cover bounds the square root of the total cost. -/
lemma cover (e : Costs v r) (g : ∀ a, 0 ≤ w a) (k : ∀ a, √(w a) ≤ v a) :
    √(∑ a, w a) ≤ r := by
  refine le_trans (sqrt_le_sqrt (sum_le_sum fun a _ => ?_)) e
  exact (sq_sqrt (g a)).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) (k a) 2)

end Costs

end

/-! Transfer from
U to E for the entire alphabet before the orientation average (sec:label). -/
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
open Decoder

variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

section
open Curve Real

variable [Field F] [DecidableEq F] {c : Chart F} {e : Geometry F} {f : A → Point F → F}
  (d : Design c e f) (M : Instruments F ι) (N : Instruments F κ)
  (m : Player (scan e M) f) (n : Player (scan e N) f)
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Apply a local label factor on the first tensor component. -/
def weight (X : Op ι) := (AL).op X *ᵥ v

/-- Transfer the factor into the left side of a tensor pairing. -/
lemma weighted_pair (X : Op ι) (Y : Op κ) : pair (weight v X) 1 Y = pair v (Bridge.gram X) Y := by
  change pair ((X ⊗ₖ (1:Op κ)) *ᵥ v) 1 Y = _
  rw [pair_factor,conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_one]; rfl

/-- Compute the squared weighted norm using the Gram operator. -/
lemma weighted_sq (X : Op ι) : N₂ (weight v X) = pair v (Bridge.gram X) 1 := by
  rw [← pair_one,weighted_pair]

/-- A right operator passes through a left weight. -/
lemma swap_weight (X : Op ι) (Y : Op κ) :
    (BR).op Y *ᵥ weight v X = weight ((BR).op Y *ᵥ v) X := by
  rw [weight,weight,mulVec_mulVec,mulVec_mulVec,(Actor.apart X Y).eq]

/-- Control total movement between the two label weights by failure. -/
lemma total_move :
    ∑ a, N₂ (weight v (m.U a) - weight v (m.E a)) ≤ pair v m.failure 1 := by
  have p (X Y : Op ι) : weight v X - weight v Y = weight v (X-Y) := by
    rw [weight,weight,weight,map_sub,sub_mulVec]
  simp only [p,weighted_sq,← pair_sum_l]
  exact pair_le_l v m.gram_move zero_le_one

/-- Mismatch of the opposite readout after weighting by a label factor. -/
def miss (T : A → Op ι) (a : A) :=
  (d.screen ι N a).cost (weight v (T a))

omit [Fintype A] in
/-- Each weighted mismatch is nonnegative. -/
lemma miss_nn (T : A → Op ι) (a : A) :
    0 ≤ miss v d N T a := Cloud.nonneg _ _

/-- The successful weights recover the total prediction error. -/
lemma actual_bad :
    ∑ a, miss v d N m.E a = badPred v m (scan e N) := by
  simp only [miss,Design.screen_cost,weighted_pair,Player.gram_E,badPred]

/-- Pass from successful to unweighted label factors at a cost of root failure. -/
theorem transfer :
    √(∑ a, miss v d N m.U a) ≤ √(badPred v m (scan e N)) + √(pair v m.failure 1) := by
  rw [← actual_bad v d M N m]
  exact ((Costs.root (miss_nn v d N m.E)).plus (Costs.bound
    (fun a => sq_nonnegative _) (total_move v M m))).cover (miss_nn v d N m.U)
    (fun a => Cloud.triangle _ _ _)

end

/-! Dinur/paper/costdecode.tex. Drop the prediction factors
after grouping by the scalar. The same lemma works on residual vectors (sec:label). -/
variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

/-- Collect squared weighted norms into a sum of Gram operators. -/
lemma sum_weight (X : A → Op ι) :
    ∑ a, N₂ (weight v (X a)) = pair v (∑ a, Bridge.gram (X a)) 1 := by
  simp only [weighted_sq,pair_sum_l]

/-- The unweighted label factors do not increase total energy. -/
lemma sum_U : ∑ a, N₂ (weight v (m.U a)) ≤ N₂ v := by
  rw [sum_weight]
  simp only [Player.gram_U,m.sumT]
  exact (pair_le_l v m.P_le zero_le_one).trans_eq (pair_one v)

/-- Group labels by their scalar prediction before dropping the factors. -/
lemma drop (x : B → ι × κ → ℂ) (g : A → B) :
    ∑ a, N₂ (weight (x (g a)) (m.U a)) ≤ ∑ b, N₂ (x b) := by
  refine le_trans (b:=∑ a, ∑ b, N₂ (weight (x b) (m.U a))) ?_ ?_
  · refine sum_le_sum fun a _ => single_le_sum (f:=fun b => N₂ (weight (x b) (m.U a)))
      (fun _ _ => sq_nonnegative _) (mem_univ _)
  rw [sum_comm]
  exact sum_le_sum fun b _ => sum_U _ m

variable (S R)

/-- First player's mean point effect lifted to the joint space. -/
def Aat (x : Point F) (i : F) := (AL).op ((S.M x).E i)
/-- Second player's mean point effect lifted to the joint space. -/
def Bat (x : Point F) (i : F) := (BR).op ((R.M x).E i)
/-- Difference of the two point effects applied to the vector. -/
def offset (x : Point F) (i : F) := (Aat (κ:=κ) S x i - Bat (ι:=ι) R x i) *ᵥ v

/-- The mean sum of squared offsets is the point discrepancy. -/
lemma mean_gap [Field F] :
    (Pts).E (fun x => ∑ i, N₂ (offset v S R x i)) = gapCost v S R := by
  rw [gapCost,meanGap,m_ip]
  refine Draw.cong _ fun x => ?_
  rw [sum_mulVec,ip_sum_r]
  refine sum_congr rfl fun i _ => (form_sq ?_ _).symm
  rw [Aat,Bat,conjTranspose_sub,((AL).positive (mean_pos S x i)).posSemidef.isHermitian.eq,
    ((BR).positive (mean_pos R x i)).posSemidef.isHermitian.eq]

end Grove
end MIPStar.GapFormal.ScalePrice
