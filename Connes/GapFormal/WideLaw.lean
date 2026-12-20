import Connes.GapFormal.WideLegal
import Connes.GapFormal.RawSides
import Connes.GapFormal.CorrectLegal

/-! costrank.tex. Scalar losses for raw affine-line laws. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wide
open Signal (Draw)
open Wire Grove.Decode Finset SumTest
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A I : Type} [Field F] [Fintype F]
local notation "Par" => (Draw.uniform F)
local notation "δ₀" => Grove.Decode.miss

local notation "Pts" => (Draw.uniform (V F))
local notation "Lns" => (Draw.uniform (V F × V F))
local notation "Dirs" => (Draw.uniform (V F × F))
open Grove.Bill Real
variable {B : Type} [Fintype A] [Fintype B]

/-- Affine lines specified by an initial point and a direction (sec:directions). -/
abbrev Lines (F : Type) := V F × V F
/-- Report laws on ordinary line questions (sec:directions). -/
abbrev Reports (F : Type) [Fintype F] := Lines F → Draw (Answer F)
variable (ρ : Reports F)

/-- Law obtained by evaluating a sampled report at a given parameter (sec:directions). -/
def localLaw (w : Lines F) (t : F) := (ρ w).map (readAt t)
/-- Conditional readout law for a line through a point (sec:directions). -/
def nearby (x : V F) (s : V F × F) := localLaw ρ (through x s) s.2
/-- Mean readout law over the lines through a given point (sec:directions). -/
def pointLaw (x : V F) := (Dirs).bind (nearby ρ x)
/-- Squared mass of the conditional readout law (sec:directions). -/
def pay (x : V F) (s : V F × F) := mass (nearby ρ x s).w
/-- Squared distance from that law to its point mean (sec:directions). -/
def price (x : V F) (s : V F × F) := Grove.Decode.dist (nearby ρ x s).w (pointLaw ρ x).w

/-- W, v and α in the weighted collision estimate (sec:directions). -/
def rawLoss := 1 - (Pts).E fun x => (Dirs).E (pay ρ x)
/-- Mean squared variation over raw line choices at a point (sec:directions). -/
def change := (Pts).E fun x => (Dirs).E (price ρ x)
/-- Mean collision loss of the point laws (sec:directions). -/
def loss := 1 - (Pts).E fun x => mass (pointLaw ρ x).w
/-- Raw collision loss plus the directional change price (sec:directions). -/
def tariff := rawLoss ρ + 433/100*change ρ
/-- Mean readout mass assigned to a point prediction (sec:directions). -/
def hit (g : V F → F) := (Pts).E fun x => (pointLaw ρ x).w (g x)
/-- Split the point loss into raw loss and directional change (sec:directions). -/
lemma loss_eq : loss ρ = rawLoss ρ + change ρ := by
  have k (x : V F) : (Dirs).E (price ρ x) =
      (Dirs).E (pay ρ x) - mass (pointLaw ρ x).w := by
    unfold price pay
    simp only [Grove.Decode.dist,mass,Draw.sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => dist_moment (Dirs) (fun s => (nearby ρ x s).w i)
  simp only [loss,rawLoss,change,k,Draw.sub]
  ring

/-- The charged raw loss covers the point collision loss (sec:directions). -/
lemma loss_le : loss ρ ≤ tariff ρ := by
  have v : 0 ≤ change ρ :=
    (Pts).nn fun _ => (Dirs).nn fun _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [loss_eq,tariff]
  linarith only [v]

#print axioms loss_eq
#print axioms loss_le
end MIPStar.GapFormal.ScalePrice.Wide
