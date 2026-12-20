import Connes.GapFormal.Stage2Full

/-! costpacked.tex. The six budgets and the two exact means. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform


/-- Per-position storage per old slot in each of the six prompt families (sec:packed). -/
def cost {L : Type} : Role L → ℕ
  | .one => 63047
  | .two => 5400
  | .three _ => 5400
  | .ask => 4060
  | .mirror => 3600
  | .ref _ => 20120

/-- Every question role costs at most 63047 units (sec:packed). -/
lemma capped {L : Type} (i : Role L) : cost i ≤ 63047 := by
  cases i <;> norm_num [cost]

/-- Storage cost of Alice's role (sec:packed). -/
def east (i : Alice) := cost i.1
/-- Storage cost of Bob's role (sec:packed). -/
def west (j : Bob) := cost j.1

/-- Compute Alice's exact mean cost including alias multiplicities (sec:packed). -/
lemma east_mean : (U Alice).E (fun i => (east i : ℝ)) = 14457564/1024 := by
  simp only [Draw.E,Draw.uniform,Tableau.sizeA,← mul_sum,Fintype.sum_sigma,east,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Tableau.sum_role]
  norm_num [cost,countA,Incidence.Label]

/-- Compute Bob's exact mean cost including alias multiplicities (sec:packed). -/
lemma west_mean : (U Bob).E (fun j => (west j : ℝ)) = 3574024/256 := by
  simp only [Draw.E,Draw.uniform,Tableau.sizeB,← mul_sum,Fintype.sum_sigma,west,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Tableau.sum_role]
  norm_num [cost,countB]

#print axioms capped
#print axioms east_mean
#print axioms west_mean
end MIPStar.GapFormal.ScalePrice.Second
