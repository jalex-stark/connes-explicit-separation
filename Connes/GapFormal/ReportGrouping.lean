import Connes.GapFormal.ImageStage

/-! Dinur/paper/costpacked.tex. Forget the unused answer fields
before applying the comparison of measured reports. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

variable {A P F : Type} [Fintype A] [Fintype P] [Fintype F] [DecidableEq P]
  [DecidableEq F] [DecidableEq ι] (C : Projectors A ι) (s : A → P) (v : P → F)

/-- Grouping outcomes twice equals grouping by the composite label (sec:packed). -/
theorem grouped : coarse (coarse C s) v = coarse C (fun x => v (s x)) := by
  have e : (coarse (coarse C s) v).E = (coarse C (fun x => v (s x))).E := by
    funext i
    apply BridgeWalsh.proj_ext C
    intro a
    rw [show (coarse (coarse C s) v).E i*C.E a =
      (coarse (coarse C s) v).E i*((coarse C s).E (s a)*C.E a) by
        rw [coarse_fine,if_pos rfl],← Matrix.mul_assoc,coarse_fine,coarse_fine]
    split <;> simp only [coarse_fine,if_true,Matrix.zero_mul]
  generalize coarse (coarse C s) v = X at *
  generalize coarse C (fun x => v (s x)) = Y at *
  cases X
  cases Y
  simp only [Projectors.mk.injEq]
  exact e

/-- The same grouping identity holds after transposing the effects (sec:packed). -/
theorem report_eq :
    coarse (flipped (coarse C s)) v = flipped (coarse C (fun x => v (s x))) := by
  rw [← flipped_coarse,grouped]

#print axioms grouped
#print axioms report_eq
end MIPStar.GapFormal.HS
