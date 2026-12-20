import Connes.GapFormal.TwoSuccess

/-! Dinur/paper/costdirect.tex, last claim on the full vector.
Compare on the midpoint, then pay only half of the displacement. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

open Real
namespace Stack
variable {A ι : Type} [Fintype A] [Fintype ι]
  (H K : Stack A ι) (u v : ι → ℂ)

variable (m : ι → ℂ)

/-- Move the mismatch estimate to the second vector at half the displacement cost (sec:direct). -/
theorem to_second (hk : H.Across K) :
    √(N₂ (H.miss K *ᵥ v)) ≤ size (H.delta K m v)+√(N₂ (m-v))/2 := by
  let p := (1/2:ℝ) • (m+v)
  have hp : v-p = (1/2:ℝ) • (v-m) := by unfold p; module
  have e := vector_add (H.miss K *ᵥ p) (H.miss K *ᵥ (v-p))
  rw [← mulVec_add,add_comm p,sub_add_cancel] at e
  refine (sqrt_le_iff.mpr ⟨by positivity,e⟩).trans ?_
  refine add_le_add (midpoint H K m v hk) ((sqrt_le_sqrt (hk.mismatch.contract _)).trans ?_)
  rw [hp,sq_scale,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2),flip_sub]
  exact le_of_eq (by ring)

variable [DecidableEq ι] (B F : Stack A ι)
  (hb : B.S = 1) (hf : F.S = 1) (hk : K.S = 1)
include hb hf hk

/-- Connect the last claim through midpoint readouts to the comparison on separate vectors
(sec:direct). -/
lemma last_link :
    H.delta K m v =
      H.delta B m m+
      (fun a => H.S *ᵥ B.delta F m m a)+
      (fun a => H.S *ᵥ (F.E a *ᵥ (m-u)))+
      (fun a => H.S *ᵥ F.delta K u v a) := by
  funext a
  simp only [Pi.add_apply,delta,hf,hb,hk,Matrix.mul_one,Matrix.one_mul,
    mulVec_sub,mulVec_mulVec]
  abel

/-- B is the independent line, F the inspected line, and K the complete opposite full readout. H
is the successful decoder for the first side (sec:direct). -/
theorem last_vector (h₁ : H.Across K) (h₂ : H.Across B) (h₃ : B.Across F) :
    √(N₂ (H.miss K *ᵥ v)) ≤
    √(N₂ (H.miss B *ᵥ m))+√(N₂ (B.miss F *ᵥ m))+
    (1/2+1/√2)*√(N₂ (m-u))+√(F.dist K u v/2)+√(N₂ (u-v))/2 := by
  have h : size (H.delta K m v) ≤
      √(N₂ (H.miss B *ᵥ m))+√(N₂ (B.miss F *ᵥ m))+
        √(N₂ (m-u))/√2+√(F.dist K u v/2) := by
    rw [last_link H K u v m B F hb hf hk,← delta_self H B m h₂,← delta_self B F m h₃,
      ← size_delta F K u v]
    refine (size_add _ _).trans (add_le_add ?_ (size_cut H.total _))
    refine (size_add _ _).trans (add_le_add ?_ ((size_cut H.total _).trans (size_move F _)))
    exact (size_add _ _).trans (add_le_add_right (size_cut H.total _) _)
  refine (to_second H K v m h₁).trans ?_
  rw [div_eq_mul_one_div (√(N₂ (m-u))) (√2)] at h
  linarith only [h,triangle m u v]

end Stack
#print axioms Stack.to_second
#print axioms Stack.last_vector
end MIPStar.GapFormal.ScalePrice
