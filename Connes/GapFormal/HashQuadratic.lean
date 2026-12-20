import Connes.GapFormal.HiddenSlots

/-! Dinur/paper/costshort.tex eq:merged. Squared norms of sums
after coarsening a vector family to seven bits. -/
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

/-- Move a sum in the first argument through the real inner product (eq:merged). -/
lemma ip_sum_left (v : A → ι → ℂ) (u : ι → ℂ) :
    ip (∑ i, v i) u = ∑ i, ip (v i) u := by
  rw [ip_sym,ip_sum_r]
  exact sum_congr rfl fun i _ => ip_sym ..

/-- Expand the squared norm of a finite sum into ordered pairings (eq:merged). -/
lemma sum_sq (v : A → ι → ℂ) :
    N₂ (∑ i, v i) = ∑ i, ∑ j, ip (v i) (v j) := by
  rw [← ip_self,ip_sum_left]
  simp only [ip_sum_r]

variable (k : FunctionSet F) (v : F → ι → ℂ)
/-- Collect vectors having the same seven-bit output (eq:merged). -/
def gather (d : Seven) := ∑ x, if k x = d then v x else 0

omit [Fintype F] in
/-- Only equal compressed labels contribute to the grouped pairing (eq:merged). -/
lemma fold (x y : F) :
    (∑ d, ip (if k x = d then v x else 0) (if k y = d then v y else 0)) =
    hit k x y*ip (v x) (v y) := by
  rw [sum_eq_single (k x)]
  · by_cases h : k y = k x <;> simp [hit,h,ip]
  · intro d _ ne
    simp [ne.symm,ip]
  · simp

/-- Expand compressed energy as a sum over colliding pairs (eq:merged). -/
lemma compressed :
    ∑ d, N₂ (gather k v d) = ∑ x, ∑ y, hit k x y*ip (v x) (v y) := by
  simp only [gather,sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y _ => fold k v x y

variable (m : Masks F)

/-- Compute the mean grouped energy at a fixed shared coefficient (eq:merged). -/
theorem second (a : Nine) :
    (m.atKey a).E (fun k => ∑ d, N₂ (gather k v d)) =
      (1-chi)*(∑ x, N₂ (v x))+chi*N₂ (∑ x, v x) := by
  have e (x y) : (m.atKey a).E (fun k => hit k x y) * ip (v x) (v y) =
      (if y = x then (1-chi)*N₂ (v x) else 0)+chi*ip (v x) (v y) := by
    by_cases h : y = x
    · subst y; simp only [hit,if_true,Draw.const,ip_self]; ring
    rw [m.fixed _ _ _ h,if_neg h,zero_add]
  simp only [compressed,Draw.sum,Draw.scale',e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,
    sum_sq,Finset.mul_sum]

#print axioms compressed
#print axioms second
end Leakage
end MIPStar.GapFormal.ScalePrice
