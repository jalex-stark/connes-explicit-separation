import Connes.Phase3Obstruction.Stage

/-!
Cancel the common prefix u and the adjacent inverse pair before
lifting the longest equation. Its compressed word has 18 rotation
and 13 shear occurrences. The second longest test is handled using
the joint three-coordinate bound for r,t,c.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Matrix Finset ConnesSeven
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

variable {d : ℕ} [NeZero d] {B : Base d} {P : CMatrix d} {r s α β : ℝ}

theorem cancelWord {G : Type*} [Group G] (t u v : G) :
    u⁻¹ * ck (ck u v) (ck t u) = ad v u⁻¹ * ck t u * ad v u * ad t u⁻¹ := by
  unfold ck ad
  group

section
variable {γ : ℝ} {F : Matrix (Fin d) (Fin P.rank) ℂ} {U : Six P.rank} [NeZero P.rank]
    (h : Coupled B P F U r s) (rot : Lift F B.r U.r α) (t : Lift F B.t U.t β)
    (c : Lift F B.c U.c γ)
    (hpair : 18*α + 13*β ≤ 23*r)
    (htriple : 10*α + 2*β + 9*γ ≤ 14*r)
include h rot t c hpair htriple

end

end MIPStar.Connes.Phase3Obstruction
