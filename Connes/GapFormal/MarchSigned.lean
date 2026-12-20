import Connes.GapFormal.MarchSelect

/-! costshift.tex. Signed summands on the opposite answer stack. -/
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
open BridgeHybrid (mismatch)

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (D : Projectors B ι) (v : ι → ℂ)
local notation "Z" => Q × V

/-- Apply the sign for the selected question to a data branch (sec:freegame). -/
def signedData (b : B) (k : V) :=
  signed T.scheme (group J T.label) (index T b) k *ᵥ D.E b *ᵥ v

/-- Part of the data comparison cost associated with one opposite outcome (sec:freegame). -/
def partialCost (b : B) :=
  ∑ a, if compare T a b then N₂ (J.E a *ᵥ D.E b *ᵥ v) else 0

omit [Fintype Q] [Fintype V] [Fintype I] [DecidableEq V] in
/-- Each partial cost is nonnegative (sec:freegame). -/
lemma partial_nn (b : B) : 0 ≤ partialCost T J D v b :=
  sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

omit [Fintype I] [DecidableEq I] in
/-- A signed joint block has at most its unsigned mass (sec:freegame). -/
lemma signed_contract (b : B) (k : V) (a : A) :
    N₂ (J.E a *ᵥ signedData T J D v b k) ≤ N₂ (J.E a *ᵥ D.E b *ᵥ v) := by
  rw [signedData,signed,mulVec_mulVec,mul_band,smul_mulVec,sq_scale]
  unfold coeff
  split
  · rw [sign_sq,one_mul]
  · rw [zero_pow (by decide),zero_mul]
    exact sq_nonnegative _

/-- Cost of failing the data comparison after the signed move (sec:freegame). -/
def penalty (b : B) (k : V) :=
  ∑ a, if mismatch (T.old a) (T.answer b) then
    N₂ (J.E a *ᵥ walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v) else 0

omit [Fintype I] in
/-- Bound the conditional penalty by the movement and original partial error (sec:freegame). -/
lemma penalty_le (b : B) (k : V) :
    penalty T J X D v b k ≤
      (√(N₂ (target T J X D v b k)) + √(partialCost T J D v b))^2 := by
  refine (mask J (walk T.scheme X (index T b) k *ᵥ D.E b *ᵥ v)
    (signedData T J D v b k) (fun a => mismatch (T.old a) (T.answer b))).trans ?_
  refine pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (sqrt_le_sqrt ?_)) _
  refine sum_le_sum fun a _ => ?_
  by_cases e : mismatch (T.old a) (T.answer b)
  · have m : compare T a b := by
      simp only [compare,mismatch,decide_eq_true_eq] at e ⊢
      exact fun h => e (congrArg Prod.snd h)
    rw [if_pos e,if_pos m]
    exact signed_contract T J D v b k a
  rw [if_neg e]
  split
  · exact sq_nonnegative _
  exact le_rfl

#print axioms signed_contract
#print axioms penalty_le
end MIPStar.GapFormal.ScalePrice.Travel
