import Connes.GapFormal.ScoreVariance

/-! costdirections.tex eq:momentgoal for arbitrary laws on degree-fourteen reports. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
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


/-- Report laws on ordinary line questions (eq:momentgoal). -/
abbrev Reports (F : Type) [Fintype F] := Line F → Draw (Word F)

/-- Sum of squared weights of a finite vector (eq:momentgoal). -/
def mass (u : A → ℝ) := ∑ i, (u i)^2
/-- Squared Euclidean distance of two finite vectors (eq:momentgoal). -/
def dist (u v : A → ℝ) := ∑ i, (u i - v i)^2
/-- Euclidean inner product of two finite vectors (eq:momentgoal). -/
def inner (u v : A → ℝ) := ∑ i, u i*v i

variable (ρ : Reports F)

/-- Law of the scalar readout of a line report at a parameter (eq:momentgoal). -/
def localLaw (w : Line F) (t : F) := (ρ w).map (evalAt (n:=14) t)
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

/-- Compute centered variance from the first two moments (eq:momentgoal). -/
lemma dist_moment (p : Draw A) (f : A → ℝ) :
    p.E (fun j => (f j - p.E f)^2) = p.E (fun j => (f j)^2) - (p.E f)^2 := by
  simp only [sub_sq,p.add,p.sub,p.const,p.scale',p.scale]
  ring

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

#print axioms loss_eq
#print axioms loss_le
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
