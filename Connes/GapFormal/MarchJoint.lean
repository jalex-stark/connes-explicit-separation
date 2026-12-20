import Connes.GapFormal.MarchCenter

/-! costshift.tex. Translation, signed component, and outside-question charge. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Travel
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part

variable {Q V : Type} [AddCommGroup V] [Fintype V] (K : Scheme Q V)
local notation "Z" => Q × V
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q]
    [DecidableEq V] (J : Projectors (Q × V) ι) (X : Projectors V ι) (v : ι → ℂ)
    (z : Q × V)

/-- Translation selected by the question and the private shift tape (sec:freegame). -/
def walk (q : Q) (k : V) := obs X (fun u => K.mark q u k)
/-- Character coefficient supported on one question (sec:freegame). -/
def coeff (q : Q) (k : V) (a : Z) := if a.1 = q then sign K q a.2 k else 0
/-- Signed diagonal operator on a specified question (sec:freegame). -/
def signed (q : Q) (k : V) := diag J (coeff K q k)
/-- Projector onto the selected question (sec:freegame). -/
def branch (q : Q) := coarse J Prod.fst q

/-- Difference between the two signed actions on the selected question (sec:freegame). -/
def cost (q : Q) (k : V) :=
  walk K X q k *ᵥ branch J q *ᵥ v - signed K J q k *ᵥ v

omit [DecidableEq V] in
/-- The signed component has the norm of the question projection (sec:freegame). -/
lemma signed_sq (q : Q) (k : V) : N₂ (signed K J q k *ᵥ v) = N₂ (branch J q *ᵥ v) := by
  rw [signed,diag_sq,branch,part_sq]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : a.1 = q <;> simp [coeff,h,sign_sq]

omit [DecidableEq V] in
/-- Compute the total cost outside the reference question (sec:freegame). -/
lemma outside (k : V) :
    ∑ q, (if q = z.1 then 0 else N₂ (cost K J X v q k)) ≤
      4*other (group J Prod.fst) v z.1 := by
  rw [other,mul_sum]
  refine sum_le_sum fun q _ => ?_
  by_cases h : q = z.1
  · simp [h]
  simp only [if_neg h,cost]
  refine (double _ _).trans ?_
  rw [walk,sq_unit (obs_unit _ _),signed_sq]
  change 2*_ + 2*_ ≤ 4*N₂ (branch J q *ᵥ v)
  linarith

omit [DecidableEq V] in
/-- The signed question components preserve total squared norm (sec:freegame). -/
lemma signed_total (k : V) : ∑ q, N₂ (signed K J q k *ᵥ v) = N₂ v := by
  simp only [signed_sq]
  exact total (group J Prod.fst) v

#print axioms outside
#print axioms signed_total
end MIPStar.GapFormal.ScalePrice.Travel
