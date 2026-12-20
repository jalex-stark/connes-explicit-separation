import Connes.GapFormal.MarchGroup

/-! costshift.tex. Conjugating local answers by a sign observable. -/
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

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} (v : ι → ℂ)
variable {V : Type} [Fintype V] (X : Projectors V ι) (f : V → Bool)

/-- Conjugation by an involution preserves idempotence (sec:freegame). -/
lemma conjugation (T A : Op ι) (h : T*T = 1) (a : A*A = A) :
    T*A*T * (T*A*T) = T*A*T := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc T T,h,Matrix.one_mul,← Matrix.mul_assoc A A,a]

/-- Read an answer in the translated basis (sec:freegame). -/
def reflect (M : Projectors A ι) : Projectors A ι where
  E a := obs X f * M.E a * obs X f
  pos a := by
    simpa only [obs_star] using
      ((M.pos a).posSemidef.mul_mul_conjTranspose_same (obs X f)).nonneg
  sum := by rw [← Matrix.sum_mul,← Matrix.mul_sum,M.sum,Matrix.mul_one,obs_square]
  proj a := conjugation _ _ (obs_square X f) (M.proj a)

/-- Conjugating the first measurement preserves commutation with the opposite one (sec:freegame). -/
lemma Apart.reflectL {X : Projectors V ι} (h : Apart M N) (g : Apart X N) :
    Apart (reflect X f M) N := by
  intro a b
  have e : Commute (obs X f) (N.E b) := g.mult (fun u => sgn (f u)) b
  exact (e.mul_left (h a b)).mul_left e

/-- Transfer a conjugating sign to the input when computing a squared norm (sec:freegame). -/
lemma turn_sq (M : Projectors A ι) (a : A) :
    N₂ ((reflect X f M).E a *ᵥ v) = N₂ (M.E a *ᵥ obs X f *ᵥ v) := by
  simp only [reflect,← mulVec_mulVec,sq_unit (obs_unit X f)]

/-- Conjugation by a sign commutes with grouping outcomes (sec:freegame). -/
lemma reflect_group {S : Type} [Fintype S] [DecidableEq S]
    (M : Projectors A ι) (g : A → S) :
    group (reflect X f M) g = reflect X f (group M g) := by
  refine same_measure fun s => ?_
  simp only [group,BridgeHybrid.part,reflect,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun a _ => by split <;> simp

#print axioms reflect
#print axioms Apart.reflectL
#print axioms reflect_group
end MIPStar.GapFormal.ScalePrice.Travel
