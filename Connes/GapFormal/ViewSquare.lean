import Connes.GapFormal.RemoteView

/-! Dinur/paper/costweighted.tex eq:bothC. Orthogonality and Jensen
for a family of remote coefficients, including their difference. -/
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

variable [DecidableEq ι] (P : Projectors A ι) (T : A → Op ι)

/-- Align each coefficient with its matching projector (eq:bothC). -/
def aligned := ∑ a, P.E a * T a

/-- The aligned operator is Hermitian under the stated commutation conditions (eq:bothC). -/
lemma aligned_star (h : ∀ a, (T a)ᴴ = T a) (k : ∀ a, Commute (T a) (P.E a)) :
    (aligned P T)ᴴ = aligned P T := by
  simp only [aligned,conjTranspose_sum,conjTranspose_mul,h,(HS.orth _ _).star,(k _).eq]

/-- Multiplying by an outcome selects its matching coefficient (eq:bothC). -/
lemma aligned_left (x : A) : P.E x * aligned P T = P.E x * T x := by
  rw [aligned,Matrix.mul_sum,sum_eq_single x]
  · rw [← Matrix.mul_assoc,P.proj]
  · intro i _ e
    rw [← Matrix.mul_assoc,BridgePath.proj_orthogonal P x i (Ne.symm e),Matrix.zero_mul]
  · simp

/-- Bound the aligned square by the sum of all coefficient squares (eq:bothC). -/
lemma aligned_cap (h : ∀ a, (T a)ᴴ = T a) (k : ∀ a, Commute (T a) (P.E a)) :
    (aligned P T)^2 ≤ ∑ a, (T a)^2 := by
  have e := aligned_star P T h k
  apply form_le (by rw [conjTranspose_pow,e])
    (by simp only [conjTranspose_sum,conjTranspose_pow,h])
  intro u
  rw [form_sq e,sum_mulVec,ip_sum_r,← Leakage.resolve P (aligned P T *ᵥ u)]
  refine sum_le_sum fun a _ => ?_
  rw [mulVec_mulVec,aligned_left,← mulVec_mulVec,form_sq (h a)]
  exact (HS.orth P a).contract _

variable [Nonempty F] (S : Scan F ι) (R : View F ι)
local notation "Pts" => (Draw.uniform (Point F))

/-- Write the agreement as an average over individual lines (eq:bothC). -/
lemma raw_value : valueOp S R = mix (Pts).w fun z =>
    mix (S.lines z).w fun w => aligned (S.P z w) (R z) := by
  simp only [valueOp,Scan.M,Leakage.avg,aligned,m_sum,m_right]

/-- Bound the agreement square by the mean sum of coefficient squares (eq:bothC). -/
theorem view_square (h : ∀ z a, (R z a)ᴴ = R z a)
    (k : ∀ z a, side S (R z a)) :
    (valueOp S R)^2 ≤ mix (Pts).w fun z => ∑ a, (R z a)^2 := by
  have he (z w) := aligned_star (S.P z w) (R z) (h z) (fun a => k z a z w a)
  rw [raw_value]
  refine (m_jensen _ _ (fun z => m_herm (S.lines z) _ (he z))).trans ?_
  refine m_mono _ fun z => (m_jensen _ _ (he z)).trans ?_
  rw [← m_const (S.lines z) (∑ a, (R z a)^2)]
  exact m_mono _ fun w => aligned_cap _ _ (h z) (fun a => k z a z w a)

#print axioms aligned_cap
#print axioms view_square
end Channel
end MIPStar.GapFormal.ScalePrice
