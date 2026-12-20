import Connes.GapFormal.RawBatch

/-! costweighted.tex eq:jointM. The private comparison can use any line through each slot. -/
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

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


namespace Fault
variable {T : Type} [Fintype T] [Nonempty T] (S : Scan F ι) (u : ι → ℂ)
  (x : T → Point F) (Q : Projectors B ι) (f : T → B → F)
local notation "Par" => (Draw.uniform T)

/-- Select a raw slot followed by a private line through the resulting point (eq:jointM). -/
def hidden := (Par).bind fun i => (S.lines (x i)).map (i,·)
/-- Read a scalar on the selected private line (eq:jointM). -/
def firstP (z : T × Line F) := S.P (x z.1) z.2
/-- Compare that scalar with a full report evaluated at the selected slot (eq:jointM). -/
def loss := penalty (hidden S x) (firstP S x) Prod.fst Q f
/-- Require the full report to commute with the primary measurements (eq:jointM). -/
def free := ∀ b z w c, Commute (Q.E b) ((S.P z w).E c)

/-- Compute the average failure against a point measurement (eq:jointM). -/
lemma mean_wrong (z : Point F) (c : F) :
    ip u (u-(S.M z).E c *ᵥ u) =
    (S.lines z).E fun w => N₂ ((1-(S.P z w).E c) *ᵥ u) := by
  simp only [Scan.M,Leakage.avg,mix,sum_mulVec,smul_mulVec,ip_sub_r,ip_sum_r,ip_smul_r,
    sub_mulVec,one_mulVec,ip_self,(HS.orth _ _).complement,(HS.orth _ _).energy,Draw.sub,
    Draw.const]
  rfl

omit [Fintype B] in
/-- Averaging slot failures recovers the private comparison cost (eq:jointM). -/
lemma equal_wrong (b : B) (v : ι → ℂ) :
    (Par).E (fun j => ip v (v-(S.M (x j)).E (f j b) *ᵥ v)) =
    paid (hidden S x) (firstP S x) (fun z => f z.1 b) v := by
  simp only [mean_wrong,paid,hidden,Draw.bind_E,Draw.map_E]
  rfl

/-- Mean leakage with the second point measurement averaged over lines (eq:jointM). -/
def debt := cost (hidden S x) (firstP S x) u (fun i => S.M (x i))

/-- Charge private leakage to the raw report loss and its square (eq:jointM). -/
theorem debt_bound (h : free S Q) :
    debt S u x ≤ 5*ip u (loss S x Q f *ᵥ u) - 4*N₂ (loss S x Q f *ᵥ u) :=
  upper (hidden S x) (firstP S x) u (fun i => S.M (x i)) _ Q f
    (fun b z c => h b (x z.1) z.2 c)
    (fun b j c => mix_comm (S.lines (x j)) _ fun w => h b (x j) w c)
    (equal_wrong S x f)

/-- Expand the private leakage over two independent raw slots (eq:jointM). -/
lemma expand :
    debt S u x = (Par).E fun i => (Par).E fun j => S.original u (x i) (x j) := by
  simp only [debt,cost,hidden,Draw.bind_E,Draw.map_E]
  exact (Par).cong fun i => Draw.flip _ _ _

#print axioms debt_bound
#print axioms expand
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
