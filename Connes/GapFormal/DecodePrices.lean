import Connes.GapFormal.ScoreMoment

/-! costdirections.tex. Scalar variations of a density are paid by the directional
variance operator (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq

section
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
local notation "Pts" => (Draw.uniform (Point F))
local notation "C₁" => (Channel.variance (primary S))

variable {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)

include p g in
/-- Cauchy–Schwarz for the trace against a normalized positive matrix. -/
lemma density_cs {Y : Op ι} (s : Yᴴ = Y) : tr (Y*X)^2 ≤ tr (Y*X*Y) := by
  have r := HS.cs (Y*root p) (root p)
  rw [sqF,sqF,dot,dot,dot,conjTranspose_mul,s,root_star,root_sq,g,mul_one] at r
  rw [cycle,root_sq] at r
  rw [Matrix.mul_assoc (root p) Y,rotate (root p)] at r
  rw [rotate X Y] at r
  rw [cycle Y X Y]
  simpa only [Matrix.mul_assoc,root_sq] using r

/-- Sum of the scalar directional variances at the given density. -/
def spread (X : Op ι) := sumE S fun x l i =>
  (tr (letter S x l i*X) - tr ((S.M x).E i*X))^2

include p g in
/-- The primary variance operator covers the scalar directional spread. -/
theorem spread_le : spread S X ≤ tr (C₁*X) := by
  rw [← fluct_mass,fluct_pair,tr_agg]
  refine sum_mono S fun x l i => ?_
  have c := density_cs p g (fluct_star S x l i)
  simpa only [fluct,Matrix.sub_mul,tr_sub] using c

end Score
end Grove
end

/-! costdirections.tex eq:momentgoal for arbitrary laws on degree-fourteen reports. -/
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

section

/-- Report laws on ordinary line questions. -/
abbrev Reports (F : Type) [Fintype F] := Line F → Draw (Word F)

/-- Sum of squared weights of a finite vector. -/
def mass (u : A → ℝ) := ∑ i, (u i)^2
/-- Squared Euclidean distance of two finite vectors. -/
def dist (u v : A → ℝ) := ∑ i, (u i - v i)^2
/-- Euclidean inner product of two finite vectors. -/
def inner (u v : A → ℝ) := ∑ i, u i*v i

variable (ρ : Reports F)

/-- Law of the scalar readout of a line report at a parameter. -/
def localLaw (w : Line F) (t : F) := (ρ w).map (evalAt (n:=14) t)
/-- Law of the scalar report at a point along a given direction. -/
def nearby (x : Point F) (s : F) := localLaw ρ (name x s) (x 0)
/-- Average scalar law over the directions at a point. -/
def pointLaw (x : Point F) := (Par).bind (nearby ρ x)
/-- Collision mass of the directional scalar law. -/
def pay (x : Point F) (s : F) := mass (nearby ρ x s).w
/-- Squared distance of a directional law from its point mean. -/
def price (x : Point F) (s : F) := dist (nearby ρ x s).w (pointLaw ρ x).w

/-- W, v and α in the weighted collision estimate. -/
def rawLoss := 1 - (Pts).E fun x => (Par).E (pay ρ x)
/-- Average squared change in the scalar law over directions. -/
def change := (Pts).E fun x => (Par).E (price ρ x)
/-- Mean collision loss of the averaged point laws. -/
def loss := 1 - (Pts).E fun x => mass (pointLaw ρ x).w
/-- Charge raw collision loss and the specified multiple of directional change. -/
def tariff := rawLoss ρ + 433/100*change ρ
/-- Mean mass assigned to the prediction of a point function. -/
def hit (g : Point F → F) := (Pts).E fun x => (pointLaw ρ x).w (g x)

/-- Existence of a legal label with high agreement and the required moment bound. -/
def Recovered : Prop :=
  ∃ (g : Codes.Label F) (t : ℝ), 0 ≤ t ∧ t < 1/2 ∧
    1-t ≤ hit ρ g.val ∧ 2*t*(Score.edge-t) ≤ loss ρ

/-- Classical recovery under the charged collision loss threshold. -/
def Collision (F : Type) [Fintype F] [Field F] : Prop :=
  ∀ ρ : Reports F, tariff ρ ≤ θ → Recovered ρ

/-- Compute centered variance from the first two moments. -/
lemma dist_moment (p : Draw A) (f : A → ℝ) :
    p.E (fun j => (f j - p.E f)^2) = p.E (fun j => (f j)^2) - (p.E f)^2 := by
  simp only [sub_sq,p.add,p.sub,p.const,p.scale',p.scale]
  ring

/-- Split point collision loss into raw loss and directional change. -/
lemma loss_eq : loss ρ = rawLoss ρ + change ρ := by
  have k (x : Point F) : (Par).E (price ρ x) =
      (Par).E (pay ρ x) - mass (pointLaw ρ x).w := by
    unfold price pay
    simp only [dist,mass,Draw.sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => dist_moment (Par) (fun s => (nearby ρ x s).w i)
  simp only [loss,rawLoss,change,k,Draw.sub]
  ring

/-- The charged loss dominates the point collision loss. -/
lemma loss_le : loss ρ ≤ tariff ρ := by
  have v : 0 ≤ change ρ :=
    (Pts).nn fun _ => (Par).nn fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [loss_eq,tariff]
  linarith only [v]

end

/-! Evaluate the report distributions against a density (sec:directions). -/
open Codes

variable [DecidableEq ι] [DecidableEq F] (s : Fin 18 ↪ F)
  (b : Bundle F) (M : Instruments F ι) {X : Op ι} (p : 0 ≤ X) (g : tr X = 1)
local notation "S₁" => (scan (b.geometry s) M)

/-- Distribution of a line measurement evaluated against a density. -/
def measured (w : Line F) : Draw (Word F) where
  w i := tr ((M.line w).E i*X)
  pos i := positive_pair ((M.line w).pos i) p
  total := by rw [← tr_sum,← Matrix.sum_mul,(M.line w).sum,Matrix.one_mul,g]

/-- Read a directional probability as the trace against a scalar projector. -/
lemma report_weight (x : Point F) (u i : F) :
    (nearby (measured M p g) (chart s x) u).w i =
    tr (Flow.letter S₁ x (name (chart s x) u) i*X) := by
  simp only [nearby,localLaw,Draw.map,Signal.push,measured,Flow.letter,scan,Bundle.geometry,
    Codes.scalar,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.sum_mul,tr_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp [tr]

/-- Read a point probability as the trace against a mean point effect. -/
lemma point_weight (x : Point F) (i : F) :
    (pointLaw (measured M p g) (chart s x)).w i = tr (((S₁).M x).E i*X) := by
  rw [Scan.M,Leakage.avg]
  simp only [← m_right,mixed_trace]
  change (Par).E (fun u => (nearby (measured M p g) (chart s x) u).w i) =
    (through (chart s) x).E (fun w => tr (((S₁).P x w).E i*X))
  rw [through,Draw.map_E]
  exact (Par).cong fun u => report_weight s b M p g x u i

/-! Read the classical collision loss back in the original chart (sec:directions). -/

omit [DecidableEq F] in
/-- Reindex a uniform point average by the chart. -/
lemma chart_avg (f : Point F → ℝ) : (Pts).E f = (Pts).E (fun x => f (chart s x)) :=
  (uniform_equiv (chart s).toEquiv f).symm

/-- Identify raw report loss with one minus operator collision. -/
lemma raw_eq :
    rawLoss (measured M p g) = 1-Flow.collision S₁ X := by
  rw [rawLoss,chart_avg s]
  apply congrArg (fun z => 1-z)
  refine (Pts).cong fun x => ?_
  have l : (S₁).lines x = (Par).map (name (chart s x)) := rfl
  rw [l,Draw.map_E]
  refine (Par).cong fun u => ?_
  simp only [pay,mass,report_weight s b M p g,Flow.letter]

/-- Identify directional change with the spread of the measurement. -/
lemma change_eq :
    change (measured M p g) = Score.spread S₁ X := by
  rw [change,chart_avg s]
  refine (Pts).cong fun x => ?_
  have l : (S₁).lines x = (Par).map (name (chart s x)) := rfl
  rw [l,Draw.map_E]
  refine (Par).cong fun u => ?_
  simp only [price,dist,report_weight s b M p g,point_weight s b M p g]

/-- Evaluate prediction mass as a trace pairing. -/
lemma hit_eq (k : Label F) :
    hit (measured M p g) k.val = tr (prediction S₁ (report s) k*X) := by
  rw [hit,chart_avg s,prediction,← m_right,mixed_trace]
  exact (Pts).cong fun x => point_weight s b M p g x _

/-- The operator price covers the classical charged loss. -/
theorem charged : tariff (measured M p g) ≤ Score.debit S₁ X := by
  rw [tariff,raw_eq s b M p g,change_eq s b M p g,Score.debit]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Score.spread_le S₁ p g) (by norm_num))

end Decode
end Grove

end MIPStar.GapFormal.ScalePrice
