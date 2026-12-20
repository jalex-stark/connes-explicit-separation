import Connes.GapFormal.MergeLeak

/-! Dinur/paper/costbatch.tex and costshort.tex. The second slot
has a POVM because its private direction has already been averaged. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Leakage
open Wire Hash
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [DecidableEq ι] (p : Draw A) (P : A → Projectors F ι) (k : FunctionSet F)

/-- Average the line projectors to obtain a point POVM (sec:ramp). -/
def avg : POVM F ι where
  E c := mix p.w fun x => (P x).E c
  posSemidef c := (mix_nn p.pos _ fun x => (P x).pos c).posSemidef
  sum_eq_one := by
    rw [mix_sum]
    simp only [Projectors.sum,mix,← sum_smul,p.total,one_smul]

/-- Coarse graining commutes with averaging over private lines (sec:ramp). -/
lemma mean_coarse (c : Seven) :
    (localPOVM (avg p P) k).E c = mix p.w fun x => (HS.coarse (P x) k).E c := by
  simp only [localPOVM,BridgeJoin.group,avg,HS.coarse,BridgeHybrid.group,BridgeHybrid.part,
    mix,Finset.smul_sum]
  rw [sum_comm (f:=fun x y => p.w x • (if k y = c then (P x).E y else 0))]
  apply sum_congr rfl
  intro y _
  split <;> simp

omit [DecidableEq ι] in
/-- A common commuting operator also commutes with the mean (sec:ramp). -/
lemma mix_comm {D : Op ι} (R : A → Op ι) (h : ∀ x, Commute D (R x)) :
    Commute D (mix p.w R) := by
  unfold Commute SemiconjBy mix
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,(h _).eq]

omit [Fintype A] in
/-- Commutation survives grouping the outcomes of a measurement (sec:ramp). -/
lemma coarse_comm (T : Projectors F ι) {D : Op ι} (h : ∀ x, Commute D (T.E x)) (c : Seven) :
    Commute D ((HS.coarse T k).E c) := by
  unfold Commute SemiconjBy
  simp only [HS.coarse,BridgeHybrid.group,BridgeHybrid.part,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split <;> [exact (h i).eq; simp]

/-- The hashed average commutes with every common commuting operator (sec:ramp). -/
lemma avg_comm {D : Op ι} (h : ∀ x i, Commute D ((P x).E i)) (c : Seven) :
    Commute D ((localPOVM (avg p P) k).E c) := by
  rw [mean_coarse]
  exact mix_comm p _ fun x => coarse_comm k _ (h x) c

/-- Failure on the averaged POVM is the mean of the line failure forms (sec:ramp). -/
lemma avg_wrong (c : Seven) (u : ι → ℂ) :
    ip u (u-(localPOVM (avg p P) k).E c *ᵥ u) =
    p.E fun x => N₂ ((1-(HS.coarse (P x) k).E c) *ᵥ u) := by
  simp only [mean_coarse,mix,sum_mulVec,smul_mulVec,ip_sub_r,ip_sum_r,ip_smul_r,
    sub_mulVec,one_mulVec,ip_self,(HS.orth _ _).complement,(HS.orth _ _).energy,p.sub,
    p.const]
  rfl

#print axioms mean_coarse
#print axioms avg_wrong
end Leakage
end MIPStar.GapFormal.ScalePrice
