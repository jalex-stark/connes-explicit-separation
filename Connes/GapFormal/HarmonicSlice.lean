import Connes.GapFormal.HarmonicBook

/-! costblock.tex. Functional calculus under block compression
when the scalar function vanishes at zero. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator

open Block
variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)

variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

variable (P R : Projectors F ι)


/-- Spectral functions preserve an intertwining relation (sec:flow). -/
lemma intertwine (T : Op ι) (g : T*Y = X*T) (f : ℝ → ℝ) :
    T * fc b f = fc a f * T := by
  have m (i : ι) : (basis a).E i * (T*fc b f) = (basis a).E i * (fc a f*T) := by
    have r : (basis a).E i * T * Y = eig a i • ((basis a).E i*T) := by
      rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,mul_eig,Matrix.smul_mul]
    rw [← Matrix.mul_assoc,fc_point b f r,← Matrix.mul_assoc]
    change _ = (basis a).E i * act a (f ∘ eig a) * T
    rw [mul_act,Matrix.smul_mul]
    rfl
  simpa only [← Matrix.sum_mul,(basis a).sum,Matrix.one_mul] using
    (sum_congr (s₁ := univ) rfl (fun i _ => m i))

/-- Identify a block image with the corresponding part of the full image (sec:flow). -/
lemma slice_eq (i : F) (u : ℝ) : slice Q h P i u = sample Q h P u * P.E i := by
  let f (x : ℝ) := level Q x u
  let p := Flow.part_pos H P h i
  have g : P.E i * Flow.part P H i = Flow.part P H i := by
    rw [Flow.part,← Matrix.mul_assoc,← Matrix.mul_assoc,P.proj]
  have m : P.E i * Flow.part P H i = pinch P H * P.E i :=
    g.trans (pinch_right _ _ _).symm
  have r : (1-P.E i)*fc p f = 0 := by
    rw [fc_point p f (a := 0) (by rw [Matrix.sub_mul,Matrix.one_mul,g,sub_self,zero_smul])]
    rw [show f 0 = 0 from zero_mul _,zero_smul]
  rw [slice,sample,image_eq,image_eq]
  change fc p f = fc (pinch_pos P h) f * P.E i
  rw [← intertwine (pinch_pos P h) p _ m]
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at r
  exact r

/-- The individual block images sum to the complete image (sec:flow). -/
lemma sum_slice (u : ℝ) : ∑ i, slice Q h P i u = sample Q h P u := by
  simp only [slice_eq,← Matrix.mul_sum,P.sum,Matrix.mul_one]

/-- An outcome projector fixes its own block image (sec:flow). -/
lemma slice_support (i : F) (u : ℝ) :
    P.E i*slice Q h P i u = slice Q h P i u := by
  rw [slice_eq,← Matrix.mul_assoc,sample_comm,Matrix.mul_assoc,P.proj]

#print axioms slice_eq
#print axioms sum_slice
end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
