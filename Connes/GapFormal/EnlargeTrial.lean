import Connes.GapFormal.EnlargeLens

/-! Dinur/paper/costdirect.tex eq:dualtest. The decoder ancillas
preserve both entropy charges separately, even for the cuts. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Enlarge
open BridgePath
variable {ι κ L D X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype L] [Fintype D] [Fintype X]
    (l : Dilation L ι ι) (r : Dilation L κ κ)

/-- Embed the bipartite vector using both local isometries (eq:dualtest). -/
def vec (v : ι × κ → ℂ) := (l.W ⊗ₖ r.W) *ᵥ v

/-- Embedding preserves the squared vector norm (eq:dualtest). -/
lemma len (v : ι × κ → ℂ) : N₂ (vec l r v) = N₂ v := by
  rw [vec,sq_factor,Bridge.gram,Bridge.gram,l.iso,r.iso,pair_one]

/-- Vector differences commute with the embedding (eq:dualtest). -/
lemma diff (v w : ι × κ → ℂ) :
    vec l r v - vec l r w = vec l r (v-w) := (mulVec_sub _ _ _).symm

/-- Joint action by pushed operators agrees with embedding the original action (eq:dualtest). -/
lemma proj (P : Op ι) (Q : Op κ) (v : ι × κ → ℂ) :
    (push l P ⊗ₖ push r Q) *ᵥ vec l r v = vec l r ((P ⊗ₖ Q) *ᵥ v) := by
  rw [vec,vec,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
    push_W,push_W]

/-- The left action on an embedded vector recovers the original left action (eq:dualtest). -/
lemma left (P : Op ι) (v : ι × κ → ℂ) :
    (push l P ⊗ₖ (1 : Op (Fin r.n))) *ᵥ vec l r v =
    vec l r ((P ⊗ₖ (1 : Op κ)) *ᵥ v) := by
  rw [vec,vec,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
    push_W,Matrix.one_mul,Matrix.mul_one]

/-- The right action on an embedded vector recovers the original right action (eq:dualtest). -/
lemma right (Q : Op κ) (v : ι × κ → ℂ) :
    ((1 : Op (Fin l.n)) ⊗ₖ push r Q) *ᵥ vec l r v =
    vec l r (((1 : Op ι) ⊗ₖ Q) *ᵥ v) := by
  rw [vec,vec,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
    push_W,Matrix.one_mul,Matrix.mul_one]

variable {J : Type} [Nonempty X] [DecidableEq D] (b : D)
  {G : Game X X D D} {price : J → Penalty} (S : Exposure G price ι κ)

/-- Lift the exposure, its cuts and its vector charges to the enlarged spaces (eq:dualtest). -/
def bigger : Exposure G price (Fin l.n) (Fin r.n) where
  P x := extend l b (S.P x)
  Q y := extend r b (S.Q y)
  z x y := vec l r (S.z x y)
  u x := vec l r (S.u x)
  v y := vec l r (S.v y)
  D := S.D
  fix_z x y := by simp only [extend,proj,S.fix_z]
  fix_u x := by simp only [extend,left,S.fix_u]
  fix_v y := by simp only [extend,right,S.fix_v]
  norm_u x := by simpa only [len] using S.norm_u x
  norm_v y := by simpa only [len] using S.norm_v y
  cost x y := by
    simp only [extend,diff,proj,len]
    exact S.cost x y

/-- The two separate charge estimates survive the dilation (eq:dualtest). -/
theorem prices (h : Signal.Separate S) : Signal.Separate (bigger l r b S) := by
  intro x y
  simpa only [bigger,Exposure.both,extend,diff,proj,len] using h x y

/-- Every original outcome event has the same mass after dilation (eq:dualtest). -/
lemma masses (x y : X) (u : ι × κ → ℂ) (f : D → D → Bool) :
    event (vec l r u) ((bigger l r b S).P x).toProjectors
      ((bigger l r b S).Q y).toProjectors f =
    event u (S.P x).toProjectors (S.Q y).toProjectors f := by
  simp only [event,vec,bigger,pair_factor,compressed]

/-- Dilation leaves the actual rejection function unchanged (eq:dualtest). -/
lemma same_loss : Signal.loss (bigger l r b S) = Signal.loss S :=
  funext fun x => funext fun y => masses l r b S x y _ _

/-- Rejection at any fixed center transfers exactly under the embedding (eq:dualtest). -/
lemma same_reject (u) : rejectAt (bigger l r b S) (vec l r u) = rejectAt S u :=
  funext fun x => funext fun y => masses l r b S x y _ _

end Enlarge
#print axioms Enlarge.bigger
#print axioms Enlarge.prices
#print axioms Enlarge.same_loss
#print axioms Enlarge.same_reject
end MIPStar.GapFormal.ScalePrice
