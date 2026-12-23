import Connes.HalfGap.Decoder.Names
import Connes.HalfGap.Decoder.BatchIdentity
import Connes.HalfGap.Decoder.DirectionalCost
import Connes.HalfGap.Decoder.Discount
import Connes.HalfGap.Decoder.FlowCompare
import Connes.HalfGap.Decoder.FlowPenalty
import Connes.HalfGap.Decoder.GateSupport
import Connes.HalfGap.Decoder.HalfMismatch
import Connes.HalfGap.Decoder.HiddenSlots
import Connes.HalfGap.Decoder.PaidDensity
import Connes.HalfGap.Decoder.PointFunding
import Connes.HalfGap.Decoder.PromptMove
import Connes.HalfGap.Decoder.PromptSpace
import Connes.HalfGap.Decoder.RampScan
import Connes.HalfGap.Decoder.SchurCompression
import Connes.HalfGap.Decoder.ShiftTriangle
import Connes.HalfGap.Decoder.SignBessel
import Connes.HalfGap.Decoder.WordStep
import Connes.HalfGap.Lemmas.LinearMatching
import Connes.HalfGap.Lemmas.RampEndpoint
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.Slope775
import Connes.HalfGap.Lemmas.SlopeSecantE

/-! costweighted.tex. Half the average deduction is the D minus L drift. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
open Real
variable (p : Draw A) (T : A → Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

include h in
/-- The mean offset is twice the directional correction in the effort bound (sec:weighted). -/
theorem relief_sum : (Pts).E (fun x => relief (S.lines x) (S.P x) H) = 2*drift S H := by
  rw [drift,Matrix.mul_sub,tr_sub,L_pair]
  simp only [relief_eq h,Channel.D,pinch,Matrix.mul_sum,tr_sum,← m_left,mixed_trace,
    Draw.scale,Draw.sub,Scan.M,Matrix.mul_assoc]

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costweighted.tex eq:deduct. Joint and marginal estimates for the full scan. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))
variable (k : Book Q h S)
include k

/-- Bound the two integrated conditional costs separately by the variance trace (eq:deduct). -/
theorem separate :
    Q.avg (intra Q h S) ≤ 4*tr (C₁*H^2) ∧
    Q.avg (selfCost Q h S) ≤ 4*tr (C₁*H^2) := by
  have g := (Pts).mono fun x => scatter_cap Q h (S.lines x) (S.P x) (k.rule x)
    (fun j l => k.pair x j x l)
  have f := (Pts).mono fun x => (gap_cap' Q h (S.lines x) (S.P x) (k.rule x)).trans
    (lost_cap h (S.lines x) (S.P x))
  rw [Draw.scale,delta_average h S] at g f
  unfold intra selfCost
  rw [Grid.draw,Grid.draw]
  constructor <;> linarith only [g,f]

/-- Combine the two costs while retaining the directional correction (eq:deduct). -/
theorem joint :
    Q.avg (intra Q h S) + Q.avg (selfCost Q h S) ≤
      2417/1000*(2*tr (C₁*H^2)) + (1/3)*(2*drift S H) := by
  have g := (Pts).mono fun x => local_joint Q h (S.lines x) (S.P x) (k.rule x)
    (fun j l => k.pair x j x l)
  simp only [Draw.add,Draw.scale,delta_average h S,relief_sum h S] at g
  unfold intra selfCost
  rwa [Grid.draw,Grid.draw]

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costblock.tex eq:blockprice as used in costweighted.tex and costrest.tex. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)
variable (P R : Projectors F ι)
variable [Field F] (S : Scan F ι)
open Real Curve
variable (c : Chart F)
variable [DecidableEq F] (e₀ : Geometry F) (N : Instruments F ι)
local notation "S₁" => (scan e₀ N)

/-- Whole and separate blocks funded together for every positive insertion (eq:blockprice). -/
theorem price [CharP F 2] (l : e₀.lines = through c) (r : Prompt.Rare c e₀)
    (q : Fintype.card F = 2^18) : BlockPrice S₁ := by
  intro B p
  obtain ⟨V,k⟩ := exists_book p S₁
  obtain ⟨i,j⟩ := separate V p S₁ k
  obtain ⟨u,w⟩ := mean_prices V p S₁ k
  have m := Ramp.var_pos S₁ p
  have en := Ramp.en_pos S₁ p
  have t := aggregate m (Grid.nonneg _ (intra_nn V p S₁)) (Grid.nonneg _ (self_nn' V p S₁))
    (Grid.nonneg _ (variety_nn V p S₁)) en i j (joint V p S₁ k) (move_cap V p S₁)
    (motion V p c e₀ N l r k q) (cost_bound V p S₁)
  simpa only [pow_two] using settle m en (drift_nn S₁ B p) t u w

end Harmonic
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. Reduction to sorted scoring and construction of the cubic source. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel
variable [CharP F 2] (s : Fin 17 ↪ F)

/-- Point-decoding estimate at every trace-one insertion (sec:scaleprice). -/
def LocalScore : Prop :=
  ∀ (b : Bundle F) (ι : Type) [Fintype ι] [DecidableEq ι] (M : Instruments F ι)
    (m : Player (scan (b.geometry s) M) (report s)), Flow.Scored m

/-- Apply the harmonic block estimate to reduce the static inequality to the sorted score
(sec:scaleprice). -/
theorem score_static (q : Fintype.card F = 2^18) (h : LocalScore s) : LocalStatic s := by
  intro b ι _ _ M m
  exact Flow.static_from_tests m (h b ι M m)
    (Harmonic.price _ _ M rfl (rare s b q) q)

end MIPStar.GapFormal.Dim17.Codes
end

/-! costscore.tex eq:score. Retain only the predicted effect in the mean channel. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Score
open Fee Bill BridgeLift
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
local notation "Pts" => (Draw.uniform (Point F))
variable (k : A)

/-- The successful effect covers twice the dual minus the identity (eq:score). -/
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
/-- Insert the effect of a chosen prediction into the mean channel (eq:score). -/
lemma retain {X : Op ι} (p : 0 ≤ X) :
    prediction S f k * X * prediction S f k ≤ L S X := by
  refine (weighted_jensen (Pts) (matchAt S f k) (fun z => mean_star S z (f k z)) p).trans ?_
  refine m_mono _ fun z => ?_
  exact single_le_sum (f:=fun j => (S.M z).E j * X * (S.M z).E j)
    (fun i _ => self_nn p (mean_star S z i)) (mem_univ (f k z))

/-- The resolvent of success dominates the supporting line of a prediction (eq:score). -/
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

end Score
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscore.tex eq:score. From a good label to the trace inequality. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Score
open Fee Bill BridgeLift
variable [Field F] {S : Scan F ι} {f : A → Point F → F} (m : Player S f)
variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)

include p g in
/-- Turn the predicted mass of one label into a resolvent trace bound (eq:score). -/
theorem lower (k : A) {v : ℝ} (l : 1/2 ≤ v) (r : v ≤ 1)
    (hit : v ≤ tr (prediction S f k*X)) :
    gain v ≤ tr (resol S m.good * X) := by
  refine le_trans ?_ (bound_left (resolvent_lower m k l r) p)
  simp only [bar,map_add,map_sub,map_smul,map_one,fc_id,Matrix.add_mul,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.one_mul,tr_add,tr_sub,tr_smul,g,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (slope_nn l r) (sub_nonneg.mpr hit))

/-- Collision loss plus the directional variance price (eq:score). -/
def debit (S : Scan F ι) (X : Op ι) :=
  1-Flow.collision S X + 433/100*tr (Channel.variance (primary S)*X)

/-- costdirections.tex eq:momentgoal, using the charged loss at this bound. -/
def Moment (S : Scan F ι) (f : A → Point F → F) : Prop :=
  ∀ X : Op ι, 0 ≤ X → tr X = 1 → debit S X ≤ θ →
    ∃ (k : A) (t : ℝ), 0 ≤ t ∧ t < 1/2 ∧
      1-t ≤ tr (prediction S f k*X) ∧ 2*t*(edge-t) ≤ debit S X

/-- Deduce the decoder's sorted score from the moment estimate (eq:score). -/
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
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex. Scalar variations of a density are paid by the directional
variance operator. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 660000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
namespace Score
open Fee Bill BridgeLift
open Flow
variable [Field F] (S : Scan F ι)
local notation "C₁" => (Channel.variance (primary S))
variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)

/-- Sum of the scalar directional variances at the given density (sec:directions). -/
def spread (X : Op ι) := sumE S fun x l i =>
  (tr (letter S x l i*X) - tr ((S.M x).E i*X))^2

include p g in
/-- The primary variance operator covers the scalar directional spread (sec:directions). -/
theorem spread_le : spread S X ≤ tr (C₁*X) := by
  rw [← fluct_mass,fluct_pair,tr_agg]
  refine sum_mono S fun x l i => ?_
  have c := density_cs p g (fluct_star S x l i)
  simpa only [fluct,Matrix.sub_mul,tr_sub] using c

end Score
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex eq:momentgoal for arbitrary laws on degree-fourteen reports. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)

/-- Report laws on ordinary line questions (eq:momentgoal). -/
abbrev Reports (F : Type) [Fintype F] := Line F → Draw (Word F)
variable (ρ : Reports F)

/-- Law of the scalar readout of a line report at a parameter (eq:momentgoal). -/
def localLaw (w : Line F) (t : F) := (ρ w).map (evalAt (n:=13) t)

/-- Law of the scalar report at a point along a given direction (eq:momentgoal). -/
def nearby (x : Point F) (s : F) := localLaw ρ (name x s) (x 0)

/-- Average scalar law over the directions at a point (eq:momentgoal). -/
def pointLaw (x : Point F) := (Par).bind (nearby ρ x)

/-- Collision mass of the directional scalar law (eq:momentgoal). -/
def pay (x : Point F) (s : F) := mass (nearby ρ x s).w

/-- Squared distance of a directional law from its point mean (eq:momentgoal). -/
def price (x : Point F) (s : F) := dist (nearby ρ x s).w (pointLaw ρ x).w

/-- W, v and α in the weighted collision estimate (eq:momentgoal). -/
def rawLoss := 1 - (Pts).E fun x => (Par).E (pay ρ x)

/-- Average squared change in the scalar law over directions (eq:momentgoal). -/
def change := (Pts).E fun x => (Par).E (price ρ x)

/-- Mean collision loss of the averaged point laws (eq:momentgoal). -/
def loss := 1 - (Pts).E fun x => mass (pointLaw ρ x).w

/-- Charge raw collision loss and the specified multiple of directional change (eq:momentgoal). -/
def tariff := rawLoss ρ + 433/100*change ρ

/-- Mean mass assigned to the prediction of a point function (eq:momentgoal). -/
def hit (g : Point F → F) := (Pts).E fun x => (pointLaw ρ x).w (g x)

/-- Existence of a legal label with high agreement and the required moment bound (eq:momentgoal). -/
def Recovered : Prop :=
  ∃ (g : Codes.Label F) (t : ℝ), 0 ≤ t ∧ t < 1/2 ∧
    1-t ≤ hit ρ g.val ∧ 2*t*(Score.edge-t) ≤ loss ρ

/-- Classical recovery under the charged collision loss threshold (eq:momentgoal). -/
def Collision (F : Type) [Fintype F] [Field F] : Prop :=
  ∀ ρ : Reports F, tariff ρ ≤ θ → Recovered ρ

/-- Split point collision loss into raw loss and directional change (eq:momentgoal). -/
lemma loss_eq : loss ρ = rawLoss ρ + change ρ := by
  have k (x : Point F) : (Par).E (price ρ x) =
      (Par).E (pay ρ x) - mass (pointLaw ρ x).w := by
    unfold price pay
    simp only [dist,mass,Draw.sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => dist_moment (Par) (fun s => (nearby ρ x s).w i)
  simp only [loss,rawLoss,change,k,Draw.sub]
  ring

/-- The charged loss dominates the point collision loss (eq:momentgoal). -/
lemma loss_le : loss ρ ≤ tariff ρ := by
  have v : 0 ≤ change ρ :=
    (Pts).nn fun _ => (Par).nn fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [loss_eq,tariff]
  linarith only [v]

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex. Evaluate the report distributions against a density. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Par" => (Draw.uniform F)
open Codes
variable [DecidableEq ι] [DecidableEq F] (s : Fin 17 ↪ F)
  (b : Bundle F) (M : Instruments F ι) {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)
local notation "S₁" => (scan (b.geometry s) M)

/-- Distribution of a line measurement evaluated against a density (sec:directions). -/
def measured (w : Line F) : Draw (Word F) where
  w i := tr ((M.line w).E i*X)
  pos i := positive_pair ((M.line w).pos i) p
  total := by rw [← tr_sum,← Matrix.sum_mul,(M.line w).sum,Matrix.one_mul,g]

/-- Read a directional probability as the trace against a scalar projector (sec:directions). -/
lemma report_weight (x : Point F) (u i : F) :
    (nearby (measured M p g) (chart s x) u).w i =
    tr (Flow.letter S₁ x (name (chart s x) u) i*X) := by
  simp only [nearby,localLaw,Draw.map,Signal.push,measured,Flow.letter,scan,Bundle.geometry,
    Codes.scalar,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp [tr]

/-- Read a point probability as the trace against a mean point effect (sec:directions). -/
lemma point_weight (x : Point F) (i : F) :
    (pointLaw (measured M p g) (chart s x)).w i = tr (((S₁).M x).E i*X) := by
  rw [Scan.M,Leakage.avg]
  simp only [← m_right,mixed_trace]
  change (Par).E (fun u => (nearby (measured M p g) (chart s x) u).w i) =
    (through (chart s) x).E (fun w => tr (((S₁).P x w).E i*X))
  rw [through,Draw.map_E]
  exact (Par).cong fun u => report_weight s b M p g x u i

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costdirections.tex. Read the classical collision loss back in the original chart. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Par" => (Draw.uniform F)
open Codes
variable [DecidableEq ι] [DecidableEq F] (s : Fin 17 ↪ F)
  (b : Bundle F) (M : Instruments F ι) {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)
local notation "S₁" => (scan (b.geometry s) M)

omit [DecidableEq F] in
/-- Reindex a uniform point average by the chart (sec:directions). -/
lemma chart_avg (f : Point F → ℝ) : (Pts).E f = (Pts).E (fun x => f (chart s x)) :=
  (uniform_equiv (chart s).toEquiv f).symm

/-- Identify raw report loss with one minus operator collision (sec:directions). -/
lemma raw_eq :
    rawLoss (measured M p g) = 1-Flow.collision S₁ X := by
  rw [rawLoss,chart_avg s]
  apply congrArg (fun z => 1-z)
  refine (Pts).cong fun x => ?_
  have l : (S₁).lines x = (Par).map (name (chart s x)) := rfl
  rw [l,Draw.map_E]
  refine (Par).cong fun u => ?_
  simp only [pay,mass,report_weight s b M p g,Flow.letter]

/-- Identify directional change with the spread of the measurement (sec:directions). -/
lemma change_eq :
    change (measured M p g) = Score.spread S₁ X := by
  rw [change,chart_avg s]
  refine (Pts).cong fun x => ?_
  have l : (S₁).lines x = (Par).map (name (chart s x)) := rfl
  rw [l,Draw.map_E]
  refine (Par).cong fun u => ?_
  simp only [price,dist,report_weight s b M p g,point_weight s b M p g]

/-- Evaluate prediction mass as a trace pairing (sec:directions). -/
lemma hit_eq (k : Label F) :
    hit (measured M p g) k.val = tr (prediction S₁ (report s) k*X) := by
  rw [hit,chart_avg s,prediction,← m_right,mixed_trace]
  exact (Pts).cong fun x => point_weight s b M p g x _

/-- The operator price covers the classical charged loss (sec:directions). -/
theorem charged : tariff (measured M p g) ≤ Score.debit S₁ X := by
  rw [tariff,raw_eq s b M p g,change_eq s b M p g,Score.debit]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Score.spread_le S₁ p g) (by norm_num))

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end

/-! costscaleprice.tex. This section treats the classical collision estimate and the sized cubic source. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17.Codes
open Wire SumTest Curve Finset Module
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
open Lists Signal Connes.Dinur.BridgeJoin
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Fintype F] [DecidableEq F]
open Grove Channel

/-- Transfer the classical collision theorem to the sorted operator score (sec:scaleprice). -/
theorem collision_score (s : Fin 17 ↪ F) (h : Decode.Collision F) : LocalScore s := by
  intro b ι _ _ M m
  apply Score.scored m
  intro R p g a
  have c := Decode.charged s b M p g
  obtain ⟨k,t,u,v,w,z⟩ := h (Decode.measured M p g) (c.trans a)
  rw [Decode.hit_eq s b M p g] at w
  exact ⟨k,t,u,v,w,z.trans ((Decode.loss_le _).trans c)⟩

end MIPStar.GapFormal.Dim17.Codes
end

/-! costrank.tex and costdirections.tex. Orientations of a uniform incidence. -/
noncomputable section
namespace MIPStar.GapFormal.Dim17
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
namespace Decode
open Curve Bill
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Identity chart for the scalar decoding argument (sec:directions). -/
def chartId (F : Type) [Field F] : Chart F := LinearEquiv.refl F (Point F)

/-- Express a uniform point and direction by a uniform line and parameter (sec:directions). -/
lemma incident (g : Point F → Line F → ℝ) :
    (Pts).E (fun x => (Par).E fun s => g x (name x s)) =
      (Lns).E fun w => (Par).E fun t => g (run w t) w := by
  have k := through_E (chartId F) g
  simp only [through,Draw.map_E] at k
  exact k

/-- Rotate a point and direction average into a line and parameter average (sec:directions). -/
lemma rotate (g : Line F → F → ℝ) :
    (Pts).E (fun x => (Par).E fun s => g (name x s) (x 0)) =
      (Lns).E fun w => (Par).E (g w) := by
  simpa only [param] using incident (fun x w => g w (x 0))

/-- Uniform line evaluation gives a uniform point (sec:directions). -/
lemma on_point (g : Point F → ℝ) :
    (Lns).E (fun w => (Par).E fun t => g (run w t)) = (Pts).E g := by
  simpa only [Draw.const] using (incident (fun x (_ : Line F) => g x)).symm

/-- Average a function over lines through one point (sec:directions). -/
def across (g : Line F → ℝ) (x : Point F) := (Par).E fun s => g (name x s)

/-- Averaging incident line means gives the uniform line mean (sec:directions). -/
lemma across_mean (g : Line F → ℝ) : (Pts).E (across g) = (Lns).E g := by
  simpa only [across,Draw.const] using incident (fun _ w => g w)

/-- Control variation of incident averages by the line variance (sec:directions). -/
theorem across_var [CharP F 2] (q : Fintype.card F = 2^18) (g : Line F → ℝ) :
    Moving.variance (Pts) (across g) ≤ W.s₀*Moving.variance (Lns) g := by
  have e : across g = atPoint (chartId F) g := by
    funext x
    unfold atPoint through
    rw [Draw.map_E]
    rfl
  rw [e]
  exact line_bound _ q _

end Decode
end Grove
end MIPStar.GapFormal.Dim17
end
