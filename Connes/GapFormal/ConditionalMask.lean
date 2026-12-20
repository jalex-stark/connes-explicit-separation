import Connes.GapFormal.MatrixMean

/-! Dinur/paper/costweighted.tex eq:bothC. Disintegrate the actual
batch law over the point where a comparison occurs. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Channel
open Wire Hash Leakage
variable {F A B ι κ : Type} [Fintype F] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

variable [Nonempty B] [DecidableEq B] (p : Draw A) (z : A → B) (k : A → F)
  (r : Draw F)
local notation "U" => (Draw.uniform B)

/-- The point is uniform and its key has the same law at every point (eq:bothC). -/
def Lawful := ∀ f : B → F → ℝ,
  p.E (fun x => f (z x) (k x)) = (U).E fun b => r.E (f b)

variable (h : Lawful p z k r)
include h

/-- Recover the integral over one point fiber from the joint law (eq:bothC). -/
lemma recover (b : B) (f : F → ℝ) :
    p.E (fun x => if z x = b then f (k x) else 0) = (Fintype.card B : ℝ)⁻¹*r.E f := by
  rw [h (fun i j => if i = b then f j else 0)]
  rw [Draw.E,Finset.sum_eq_single b]
  · simp only [if_true,Draw.uniform]
  · intro i _ e
    simp only [if_neg e,r.const,mul_zero]
  · simp

/-- Posterior on all sampling data at the given point (eq:bothC). -/
def givenAt (b : B) : Draw A where
  w x := (Fintype.card B : ℝ)*p.w x*(if z x = b then 1 else 0)
  pos x := mul_nonneg (mul_nonneg (by positivity) (p.pos x)) (by split <;> norm_num)
  total := by
    simp only [mul_assoc,← Finset.mul_sum]
    change (Fintype.card B : ℝ)*p.E (fun x => if z x = b then 1 else 0) = 1
    rw [recover p z k r h b (fun _ => 1),r.const,mul_one,mul_inv_cancel₀]
    positivity

/-- Conditioning on a point preserves the key distribution (eq:bothC). -/
lemma key_law (b : B) (f : F → ℝ) :
    (givenAt p z k r h b).E (fun x => f (k x)) = r.E f := by
  have e := recover p z k r h b f
  have l : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simp only [givenAt,Draw.E,mul_assoc,ite_mul,one_mul,zero_mul,← Finset.mul_sum]
  rw [Draw.E] at e
  rw [e,← mul_assoc,mul_inv_cancel₀ l,one_mul]
  rfl

/-- Averaging the conditional laws recovers the original distribution (eq:bothC). -/
lemma reconstruct (f : B → A → ℝ) :
    (U).E (fun b => (givenAt p z k r h b).E (f b)) = p.E fun x => f (z x) x := by
  have l : (Fintype.card B : ℝ) ≠ 0 := by positivity
  simp only [Draw.E,givenAt,Draw.uniform,Finset.mul_sum,← mul_assoc,inv_mul_cancel_left₀ l]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (z x)]
  · simp
  · intro b _ e; simp [Ne.symm e]
  · simp

#print axioms key_law
#print axioms reconstruct
end Channel
end MIPStar.GapFormal.ScalePrice
