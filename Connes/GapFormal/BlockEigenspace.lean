import Connes.GapFormal.RampReduction

/-! costblock.tex eq:embed and costramp.tex eq:bessel. Resolve either
operator into its eigenbasis, retaining indices even in repeated eigenspaces. -/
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

namespace Block
open BridgeLift Ramp
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y)

/-- Indicator of a single eigenvector coordinate (eq:embed). -/
def coord (i j : ι) : ℝ := if i = j then 1 else 0

omit [Fintype ι] in
/-- Coordinate multiplication selects the corresponding scalar (eq:embed). -/
lemma on_coord (i : ι) (f : ι → ℝ) : coord i * f = f i • coord i := by
  ext j
  by_cases e : i = j <;> simp [coord,e]

/-- Spectral projections on individual coordinates (eq:embed). -/
def basis : Projectors ι ι where
  E i := act a (coord i)
  pos i := by
    rw [← map_zero (act a)]
    apply act_mono a
    intro j
    simp only [Pi.zero_apply,coord]
    split <;> norm_num
  sum := by
    rw [← map_sum,← map_one (act a)]
    congr 1
    ext i
    simp [Finset.sum_apply,coord]
  proj i := by
    rw [← map_mul,on_coord]
    simp [coord]

/-- Evaluate a spectral multiplier on an eigenprojection from the left (eq:embed). -/
lemma mul_act (i : ι) (f : ι → ℝ) :
    (basis a).E i * act a f = f i • (basis a).E i := by
  simp only [basis,← map_mul,on_coord,map_smul]

/-- Evaluate a spectral multiplier on an eigenprojection from the right (eq:embed). -/
lemma act_mul (i : ι) (f : ι → ℝ) :
    act a f * (basis a).E i = f i • (basis a).E i := by
  change act a f * act a (coord i) = _
  rw [← map_mul,mul_comm,map_mul]
  exact mul_act a i f

/-- Right multiplication by the operator selects the eigenvalue (eq:embed). -/
lemma mul_eig (i : ι) : (basis a).E i * X = eig a i • (basis a).E i := by
  simpa only [act_eig] using mul_act a i (eig a)

/-- Left multiplication by the operator selects the eigenvalue (eq:embed). -/
lemma eig_mul (i : ι) : X * (basis a).E i = eig a i • (basis a).E i := by
  simpa only [act_eig] using act_mul a i (eig a)

/-- Resolve a spectral multiplier as a weighted sum of eigenprojections (eq:embed). -/
lemma decompose (f : ι → ℝ) : (∑ i, f i • (basis a).E i) = act a f := by
  simp_rw [← mul_act a _ f,← Matrix.sum_mul,(basis a).sum,Matrix.one_mul]

#print axioms decompose
#print axioms eig_mul
end Block
end Grove
end MIPStar.GapFormal.ScalePrice
