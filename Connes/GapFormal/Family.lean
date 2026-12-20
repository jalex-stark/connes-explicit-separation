import Connes.GapFormal.Coupled

/-! Dinur/paper/costmoving.tex. Moments of one local family of projections
and its supported one-question vector. -/
noncomputable section
namespace MIPStar.GapFormal.Moving
open Signal Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Image Matrix Finset
open scoped MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1000000

variable {X ι : Type} [Fintype X] [Fintype ι]

/-- One question indexes one projection and a vector supported on it (sec:moving). -/
structure Family (p : Draw X) (ι : Type) [Fintype ι] where
  P : X → Op ι
  U : X → ι → ℂ
  orth : ∀ x, Orth (P x)
  fixed : ∀ x, P x *ᵥ U x = U x

omit [Fintype ι] in
/-- Means preserve vector differences (sec:moving). -/
lemma mean_diff (p : Draw X) (u v : X → ι → ℂ) :
    p.mean (fun x => u x-v x) = p.mean u-p.mean v := by
  simp only [Draw.mean,smul_sub,sum_sub_distrib]

omit [Fintype ι] in
/-- A constant vector equals its mean (sec:moving). -/
lemma mean_const (p : Draw X) (v : ι → ℂ) : p.mean (fun _ => v) = v := by
  rw [Draw.mean,← sum_smul,p.total,one_smul]

namespace Family
variable {p : Draw X} (L : Family p ι) (a : ι → ℂ)

/-- Mean operator of the local projection family (sec:moving). -/
def M := mix p.w L.P

/-- Project a fixed vector at one prompt (sec:moving). -/
def applied (x : X) := L.P x *ᵥ a

/-- Component outside the range at the prompt (sec:moving). -/
def outside (x : X) := a-L.applied a x

/-- Difference between the supported vector and the projected center (sec:moving). -/
def residual (x : X) := L.U x-L.applied a x

/-- Projecting then averaging gives the mean operator applied to the vector (sec:moving). -/
lemma mean_applied : p.mean (L.applied a) = L.M *ᵥ a := by
  simp only [Draw.mean,applied,M,mix,sum_mulVec,smul_mulVec]

/-- The mean exterior component uses the complementary mean operator (sec:moving). -/
lemma mean_outside : p.mean (L.outside a) = a-L.M *ᵥ a := by
  unfold outside
  rw [mean_diff,mean_const,L.mean_applied]

/-- Mean residual as a difference of two means (sec:moving). -/
lemma mean_residual : p.mean (L.residual a) = p.mean L.U-L.M *ᵥ a := by
  unfold residual
  rw [mean_diff,L.mean_applied]

/-- Expected energy of projected copies of a fixed vector (sec:moving). -/
lemma energy : p.E (fun x => N₂ (L.applied a x)) = ip a (L.M *ᵥ a) := by
  rw [← L.mean_applied,p.mean_ip]
  exact p.cong fun x => (L.orth x).energy a

/-- Expected energy outside the local ranges (sec:moving). -/
lemma external : p.E (fun x => N₂ (L.outside a x)) = ip a (a-L.M *ᵥ a) := by
  have h (x) : N₂ (L.outside a x) = N₂ a-N₂ (L.applied a x) := (L.orth x).complement a
  simp only [h,p.sub,p.const,L.energy,ip_sub_r,ip_self]

/-- The mean complement has nonnegative quadratic form (sec:moving). -/
lemma outside_nn : 0 ≤ ip a (a-L.M *ᵥ a) := by
  rw [← L.external]
  exact p.nn fun x => sq_nonnegative _

/-- Decompose the spread into residual and exterior energies (sec:moving). -/
lemma spread_eq : p.E (fun x => N₂ (L.residual a x)) + ip a (a-L.M *ᵥ a) =
    p.spread L.U a := by
  have h (x) : ip (L.U x) (L.applied a x) = ip (L.U x) a :=
    (L.orth x).reduce _ _ (L.fixed x)
  simp only [residual,Draw.spread,sq_sub,h,p.sub,p.add,p.scale,p.const,L.energy,
    ip_sub_r,ip_self]
  ring

/-- Residual energy costs at most the full spread (sec:moving). -/
lemma residual_le : p.E (fun x => N₂ (L.residual a x)) ≤ p.spread L.U a := by
  rw [← L.spread_eq]
  exact le_add_of_nonneg_right (L.outside_nn a)

/-- Exterior energy costs at most the full spread (sec:moving). -/
lemma external_le : ip a (a-L.M *ᵥ a) ≤ p.spread L.U a := by
  rw [← L.spread_eq]
  exact le_add_of_nonneg_left (p.nn fun x => sq_nonnegative _)

/-- Variance formula for the projected copies (sec:moving). -/
lemma var_applied : var p (L.applied a) = ip a (L.M *ᵥ a)-N₂ (L.M *ᵥ a) := by
  rw [var,L.energy,L.mean_applied]

/-- Taking the complementary projections leaves variance unchanged (sec:moving). -/
lemma var_outside : var p (L.outside a) = var p (L.applied a) := by
  rw [var,L.external,L.mean_outside,L.var_applied,sq_sub,ip_sub_r,ip_self]
  ring

/-- Exterior energy bounds the variance of projected copies (sec:moving). -/
lemma var_applied_le : var p (L.applied a) ≤ ip a (a-L.M *ᵥ a) := by
  rw [← L.var_outside,← L.external]
  exact var_le ..

/-- The mean exterior vector costs at most the exterior energy (sec:moving). -/
lemma jensen_outside : N₂ (a-L.M *ᵥ a) ≤ ip a (a-L.M *ᵥ a) := by
  have h := p.jensen (L.outside a)
  rwa [L.external,L.mean_outside] at h

/-- The mean projection operator is self-adjoint (sec:moving). -/
lemma hermitian : L.Mᴴ = L.M := by
  simp only [M,mix,conjTranspose_sum,conjTranspose_smul,star_trivial,(L.orth _).star]

/-- The mean is an effect and may have kernel (sec:moving). -/
lemma contraction [DecidableEq ι] : 0 ≤ L.M ∧ L.M ≤ 1 := by
  have h (x : X) : gram (L.P x) = L.P x := by rw [Bridge.gram,(L.orth x).star,(L.orth x).sq]
  have he (x : X) : 0 ≤ L.P x :=
    (posSemidef_conjTranspose_mul_self _).nonneg.trans_eq (h x)
  have hl (x : X) : L.P x ≤ 1 := by
    have hh := (posSemidef_conjTranspose_mul_self (1 - L.P x)).nonneg
    rw [conjTranspose_sub,conjTranspose_one,(L.orth x).star,Matrix.mul_sub,Matrix.mul_one,
      Matrix.sub_mul,Matrix.one_mul,(L.orth x).sq,sub_self,sub_zero] at hh
    exact sub_nonneg.mp hh
  refine ⟨mix_nn p.pos L.P he,?_⟩
  calc
    _ ≤ ∑ x, p.w x • (1 : Op ι) :=
      sum_le_sum fun x _ => smul_le_smul_of_nonneg_left (hl x) (p.pos x)
    _ = _ := by rw [← sum_smul,p.total,one_smul]

#print axioms spread_eq
#print axioms contraction
end Family
end MIPStar.GapFormal.Moving
