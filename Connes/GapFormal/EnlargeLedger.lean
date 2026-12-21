import Connes.GapFormal.AllComparisons

/-! Dinur/paper/costdirect.tex eq:dualtest. Use a common dilation
for all decoder measurements. Extend each original observable with
a fixed default answer off the embedded subspace. -/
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

section

/-- Transport an operator by the local dilation isometry. -/
def push (M : Op ι) := l.W*M*l.Wᴴ

/-- The pushed operator intertwines the original action through the isometry. -/
lemma push_W (M : Op ι) : push l M*l.W = l.W*M := by
  rw [push,Matrix.mul_assoc,l.iso,Matrix.mul_one]

/-- Pushing an operator commutes with adjoint. -/
lemma push_star (M : Op ι) : (push l M)ᴴ = push l Mᴴ := by
  rw [push,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,push,Matrix.mul_assoc]

/-- Pushing operators preserves their product. -/
lemma push_mul (M N : Op ι) : push l M*push l N = push l (M*N) := by
  rw [show push l N = l.W*N*l.Wᴴ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,
    push_W,Matrix.mul_assoc l.W M N]
  rfl

/-- The isometric push preserves positive semidefinite order at zero. -/
lemma push_pos {M : Op ι} (h : 0 ≤ M) : 0 ≤ push l M :=
  (h.posSemidef.mul_mul_conjTranspose_same _).nonneg

/-- Projection complementary to the image of the isometry. -/
def rest : Op (Fin l.n) := 1-push l 1

/-- The image complement is an orthogonal projection. -/
lemma rest_orth : Orth (rest l) := by
  refine ⟨by rw [rest,conjTranspose_sub,conjTranspose_one,push_star,conjTranspose_one],?_⟩
  rw [rest,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,push_mul,
    Matrix.one_mul,sub_self,sub_zero]

/-- The image complement is positive semidefinite. -/
lemma rest_pos : 0 ≤ rest l := by
  have e := (posSemidef_conjTranspose_mul_self (rest l)).nonneg
  rwa [(rest_orth l).star,(rest_orth l).sq] at e

/-- A pushed operator annihilates the complement on the right. -/
lemma push_rest (M : Op ι) : push l M*rest l = 0 := by
  rw [rest,Matrix.mul_sub,Matrix.mul_one,push_mul,Matrix.mul_one,sub_self]

/-- The complement annihilates every pushed operator on the left. -/
lemma rest_push (M : Op ι) : rest l*push l M = 0 := by
  rw [rest,Matrix.sub_mul,Matrix.one_mul,push_mul,Matrix.one_mul,sub_self]

variable [DecidableEq D] (b : D) (P : Lens D ι)

/-- Extend the measurement by placing the complementary outcome at a designated answer. -/
def extend : Lens D (Fin l.n) where
  E a := push l (P.E a)+if a=b then rest l else 0
  pos a := add_nonneg (push_pos l (P.pos a)) (by split; exact rest_pos l; exact le_rfl)
  sum := by
    rw [sum_add_distrib,sum_ite_eq' univ b,if_pos (mem_univ _)]
    unfold push
    rw [← Matrix.sum_mul,← Matrix.mul_sum,P.sum,rest,push,add_sub_cancel]
  proj a := by
    by_cases h : a = b
    · simp only [h,if_true,Matrix.add_mul,Matrix.mul_add,push_mul,P.proj,push_rest,rest_push,
        (rest_orth l).sq,zero_add,add_zero]
    · simp only [if_neg h,add_zero,push_mul,P.proj]
  cut := push l P.cut
  hermitian := by rw [push_star,P.hermitian]
  twice := by rw [push_mul,P.twice]
  commute a := by
    simp only [Matrix.mul_add,Matrix.add_mul,push_mul,P.commute]
    split <;> simp only [rest_push,push_rest,Matrix.mul_zero,Matrix.zero_mul]

/-- The extended effects act as the original effects on embedded vectors. -/
lemma extend_W (a : D) : (extend l b P).E a*l.W = l.W*P.E a := by
  simp only [extend,Matrix.add_mul,push_W]
  split
  · rw [rest,Matrix.sub_mul,Matrix.one_mul,push_W,Matrix.mul_one,sub_self,add_zero]
  · rw [Matrix.zero_mul,add_zero]

/-- Compressing an extended effect recovers the original measurement. -/
lemma compressed (a : D) : l.Wᴴ*(extend l b P).E a*l.W = P.E a := by
  rw [Matrix.mul_assoc,extend_W,← Matrix.mul_assoc,l.iso,Matrix.one_mul]

end

/-! The decoder ancillas
preserve both entropy charges separately, even for the cuts. -/
section

/-- Embed the bipartite vector using both local isometries. -/
def vec (v : ι × κ → ℂ) := (l.W ⊗ₖ r.W) *ᵥ v

/-- Embedding preserves the squared vector norm. -/
lemma len (v : ι × κ → ℂ) : N₂ (vec l r v) = N₂ v := by
  rw [vec,sq_factor,Bridge.gram,Bridge.gram,l.iso,r.iso,pair_one]

/-- Vector differences commute with the embedding. -/
lemma diff (v w : ι × κ → ℂ) :
    vec l r v - vec l r w = vec l r (v-w) := (mulVec_sub _ _ _).symm

/-- Joint action by pushed operators agrees with embedding the original action. -/
lemma proj (P : Op ι) (Q : Op κ) (v : ι × κ → ℂ) :
    (push l P ⊗ₖ push r Q) *ᵥ vec l r v = vec l r ((P ⊗ₖ Q) *ᵥ v) := by
  rw [vec,vec,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
    push_W,push_W]

/-- The left action on an embedded vector recovers the original left action. -/
lemma left (P : Op ι) (v : ι × κ → ℂ) :
    (push l P ⊗ₖ (1 : Op (Fin r.n))) *ᵥ vec l r v =
    vec l r ((P ⊗ₖ (1 : Op κ)) *ᵥ v) := by
  rw [vec,vec,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
    push_W,Matrix.one_mul,Matrix.mul_one]

/-- The right action on an embedded vector recovers the original right action. -/
lemma right (Q : Op κ) (v : ι × κ → ℂ) :
    ((1 : Op (Fin l.n)) ⊗ₖ push r Q) *ᵥ vec l r v =
    vec l r (((1 : Op ι) ⊗ₖ Q) *ᵥ v) := by
  rw [vec,vec,mulVec_mulVec,mulVec_mulVec,← mul_kronecker_mul,← mul_kronecker_mul,
    push_W,Matrix.one_mul,Matrix.mul_one]

variable {J : Type} [Nonempty X] [DecidableEq D] (b : D)
  {G : Game X X D D} {price : J → Penalty} (S : Exposure G price ι κ)

/-- Lift the exposure, its cuts and its vector charges to the enlarged spaces. -/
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

/-- The two separate charge estimates survive the dilation. -/
theorem prices (h : Signal.Separate S) : Signal.Separate (bigger l r b S) := by
  intro x y
  simpa only [bigger,Exposure.both,extend,diff,proj,len] using h x y

/-- Every original outcome event has the same mass after dilation. -/
lemma masses (x y : X) (u : ι × κ → ℂ) (f : D → D → Bool) :
    event (vec l r u) ((bigger l r b S).P x).toProjectors
      ((bigger l r b S).Q y).toProjectors f =
    event u (S.P x).toProjectors (S.Q y).toProjectors f := by
  simp only [event,vec,bigger,pair_factor,compressed]

/-- Dilation leaves the actual rejection function unchanged. -/
lemma same_loss : Signal.loss (bigger l r b S) = Signal.loss S :=
  funext fun x => funext fun y => masses l r b S x y _ _

/-- Rejection at any fixed center transfers exactly under the embedding. -/
lemma same_reject (u) : rejectAt (bigger l r b S) (vec l r u) = rejectAt S u :=
  funext fun x => funext fun y => masses l r b S x y _ _

end

/-! Dinur/paper/costdirect.tex. Auxiliary spaces leave all the
scalar and vector costs of the trial unchanged (sec:direct). -/
variable [Nonempty X] [DecidableEq D] (b : D) {t : Tariff} {f : Fees t}
  {m : Menu X} {V : X → X → D → D → Bool} {q : ℝ} {hq : 0 ≤ q}
  (S : Exposure (m.game V q hq) f.price ι κ)

/-- The dilated midpoint is the image of the original midpoint. -/
lemma middle (p : Draw X) :
    p.center p (bigger l r b S).u (bigger l r b S).v = vec l r (p.center p S.u S.v) := by
  simp only [Draw.center,Draw.mean,bigger,vec,Matrix.mulVec_smul,mulVec_add,mulVec_sum]

/-- Variation about the corresponding center is unchanged by dilation. -/
lemma variation (p : Draw X) (u : ι × κ → ℂ) :
    p.variation p (bigger l r b S).u (bigger l r b S).v (vec l r u) =
      p.variation p S.u S.v u := by
  simp only [Draw.variation,Draw.spread,bigger,diff,len]

/-- The trial ledger is invariant under adding the decoder spaces. -/
lemma loss_book :
    Menu.ledger (bigger l r b S) t = Menu.ledger S t := by
  simp only [Menu.ledger,Menu.tested,same_loss]
  rfl

/-- Enlarging the spaces preserves the total mixed price. -/
lemma costs (p : LocalTests X) :
    p.totalBill (bigger l r b S) = p.totalBill S := by
  simp only [LocalTests.totalBill,LocalTests.billed,same_loss]
  rfl

/-- Enlarging the spaces preserves joint rejection at the lifted center. -/
lemma joint (p : LocalTests X) (u) :
    p.jointCost (bigger l r b S) (vec l r u) = p.jointCost S u := by
  simp only [LocalTests.jointCost,LocalTests.pointCost,same_reject]

/-- Return the detection estimate to the original vector spaces. -/
theorem smaller
    (h : Nonempty (Detection t (Menu.ledger (bigger l r b S) t)
      (N₂ (Menu.center (bigger l r b S))) (Menu.spread (bigger l r b S)))) :
    Nonempty (Detection t (Menu.ledger S t) (N₂ (Menu.center S)) (Menu.spread S)) := by
  rwa [loss_book,Menu.spread,Menu.center,middle,len,variation] at h

end Enlarge
end MIPStar.GapFormal.ScalePrice
