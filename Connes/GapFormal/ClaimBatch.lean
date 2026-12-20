import Connes.GapFormal.WrongMean

/-! Dinur/paper/costreuse.tex, improved numerator in costweighted.tex, eq:jointM. At a fixed
report discard equal slots before charging wrong outcomes. -/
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

variable [DecidableEq ι] (p : Draw A) (P : A → Projectors Seven ι) (a : A → Seven)
  (u : ι → ℂ)

local notation "U₁₂" => (Draw.uniform (Fin 12))
variable (M : Fin 12 → POVM Seven ι) (b : Digest) (r : A → Fin 12)

/-- Excluding one specified slot retains eleven twelfths of a constant (eq:jointM). -/
lemma except_slot (i : Fin 12) (x : ℝ) :
    (U₁₂).E (fun j => if i = j then 0 else x) = (11/12)*x := by
  have e (j) : (if i = j then (0:ℝ) else x) = x - if i = j then x else 0 := by
    split <;> simp
  simp only [e,Draw.sub,Draw.const]
  simp only [Draw.uniform,Draw.E,Fintype.card_fin,Nat.cast_ofNat,
    ← Finset.mul_sum,sum_ite_eq,mem_univ,if_true]
  ring

/-- Batch charge coefficient after removing coincident slots (eq:jointM). -/
def numerator := 4+(11/12)*(1-chi)

/-- Mean leakage charge with coincident slots excluded (eq:jointM). -/
def bill :=
  p.E fun x => (U₁₂).E fun j => if r x = j then 0 else leak (P x) (M j) u

/-- Average energy of the wrong-answer projections (eq:jointM). -/
def paid := p.E (fun x => N₂ (wrong P a x *ᵥ u))
/-- Mean of the wrong-answer vectors (eq:jointM). -/
def debit := p.mean (fun x => wrong P a x *ᵥ u)

/-- Bound the leakage charge while retaining four times the energy of the mean as a deduction
(eq:jointM). -/
theorem claim
    (h : ∀ v, (U₁₂).E (fun j => ip v (v-(M j).E (b j) *ᵥ v)) = paid p P a v) :
    bill p P u M r ≤ numerator*paid p P a u - 4*N₂ (debit p P a u) := by
  refine le_trans (p.mono fun x => Draw.mono _ fun j =>
    charge (P x) u (M j) (a x) (b j) (r x = j)) ?_
  have e (x) : u - (P x).E (a x) *ᵥ u = wrong P a x *ᵥ u := (residual P a u x).symm
  simp only [Draw.add,except_slot,Draw.scale,h,e,paid,debit]
  have hc := correct_cost p P a u
  simp only [right,p.scale] at hc
  unfold numerator
  linarith only [hc]

#print axioms claim
end Leakage
end MIPStar.GapFormal.ScalePrice
