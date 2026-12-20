import Connes.GapFormal.StackNorm

/-! Dinur/paper/costdirect.tex eq:twosquare. Compare two successful
decoders on the two full vectors. Do not move a decoder past a
measurement on its own side. -/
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

variable [DecidableEq ι] (F G : Stack A ι) (hk : H.Across K)
  (hf : F.S = 1) (hg : G.S = 1) (gk : G.Across K)
include hk hf hg gk

/-- Decompose the two-success discrepancy through the intermediate readouts (eq:twosquare). -/
lemma link :
    H.delta K u v =
      (fun a => K.S *ᵥ H.delta F u u a)+
      (fun a => (H.S*K.S) *ᵥ F.delta G u v a)+
      (fun a => H.S *ᵥ G.delta K v v a) := by
  funext a
  simp only [Pi.add_apply,delta,hf,hg,Matrix.mul_one,Matrix.one_mul,
    hk.lump,gk.lump,mulVec_sub,mulVec_mulVec,← Matrix.mul_assoc,← hk.both]
  abel

/-- Each transcript is charged on its own vector and the central cost on the comparison of the
two actual full measurements (eq:twosquare). -/
theorem two_success (hu : H.Across F) :
    √(N₂ (H.miss K *ᵥ ((1/2:ℝ) • (u+v)))) ≤
    √(N₂ (H.miss F *ᵥ u))+√(F.dist G u v/2)+√(N₂ (G.miss K *ᵥ v)) := by
  refine (midpoint H K u v hk).trans ?_
  rw [link H K u v F G hk hf hg gk,← delta_self H F u hu,← delta_self G K v gk,
    ← size_delta F G u v]
  exact (size_add _ _).trans (add_le_add
    ((size_add _ _).trans (add_le_add (size_cut K.total _) (size_cut hk.alive _)))
    (size_cut H.total _))

end Stack
#print axioms Stack.link
#print axioms Stack.two_success
end MIPStar.GapFormal.ScalePrice
