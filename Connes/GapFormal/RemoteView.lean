import Connes.GapFormal.SignBessel
import Connes.GapFormal.LossAtSlot

/-! Dinur/paper/costweighted.tex eq:bothC. A remote view assigns one
Hermitian contraction per possible first-party letter at the hidden point. -/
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

variable [DecidableEq ι] [Nonempty F] (S : Scan F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Assign an operator to each point and candidate letter (eq:bothC). -/
abbrev View (F ι : Type) := Point F → F → Op ι
variable (R : View F ι)

/-- Commutation with all primary line outcomes (eq:bothC). -/
def side (D : Op ι) := ∀ z w a, Commute D ((S.P z w).E a)

/-- Hermitian remote coefficients with bounded sum of squares (eq:bothC). -/
structure Valid : Prop where
  herm : ∀ z a, (R z a)ᴴ = R z a
  bound : ∀ z, ∑ a, (R z a)^2 ≤ 1
  remote : ∀ z a, side S (R z a)

/-- Agreement operator of the primary measurement and a remote view (eq:bothC). -/
def valueOp :=
  mix (Pts).w fun z => ∑ a, (S.M z).E a * R z a

/-- Deficit in the mean sum of squared remote operators (eq:bothC). -/
def variance := 1 - mix (Pts).w fun z => ∑ a, (R z a)^2

omit [DecidableEq ι] in
/-- Commutation passes to a finite sum (eq:bothC). -/
lemma sum_commutes (D : Op ι) (T : A → Op ι) (h : ∀ i, Commute D (T i)) :
    Commute D (∑ i, T i) := by
  unfold Commute SemiconjBy
  rw [Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun i _ => (h i).eq

omit [Nonempty F] in
/-- A remote operator commutes with each averaged point effect (eq:bothC). -/
lemma mean_comm {D : Op ι} (h : side S D) (z : Point F) (a : F) :
    Commute D ((S.M z).E a) := mix_comm (S.lines z) _ fun w => h z w a

omit [Nonempty F] in
/-- Each averaged point effect is Hermitian (eq:bothC). -/
lemma mean_star (z : Point F) (a : F) : ((S.M z).E a)ᴴ = (S.M z).E a :=
  ((S.M z).posSemidef a).isHermitian.eq

namespace Valid
variable {S R} (h : Valid S R)
include h

/-- Agreement with a valid view is Hermitian (eq:bothC). -/
lemma value_star : (valueOp S R)ᴴ = valueOp S R := by
  apply m_herm
  intro z
  rw [conjTranspose_sum]
  exact sum_congr rfl fun a _ => by
    rw [conjTranspose_mul,h.herm,mean_star,(mean_comm S (h.remote z a) z a).eq]

/-- The variance of a valid view is positive semidefinite (eq:bothC). -/
lemma var_pos : 0 ≤ variance R :=
  sub_nonneg.mpr (mix_le (Pts).pos (Pts).total _ h.bound)

/-- The variance of a valid view is bounded by the identity (eq:bothC). -/
lemma var_le : variance R ≤ 1 := by
  unfold variance
  refine sub_le_self _ (mix_nn (Pts).pos _ fun z => sum_nonneg fun a _ => ?_)
  exact Channel.sq_pos (h.herm z a)

/-- The variance commutes with all primary line outcomes (eq:bothC). -/
lemma var_remote : side S (variance R) := by
  intro z w a
  apply Commute.symm
  refine (Commute.one_right _).sub_right (mix_comm (Pts) _ fun x => ?_)
  exact sum_commutes _ _ fun c => ((h.remote x c z w a).symm).pow_right 2

end Valid

#print axioms Valid.value_star
#print axioms Valid.var_pos
#print axioms Valid.var_remote
end Channel
end MIPStar.GapFormal.ScalePrice
