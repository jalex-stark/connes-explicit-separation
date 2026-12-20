import Connes.GapFormal.RawReserve

/-! costfirst.tex. Feed a repeated ordinary view into costweighted.tex eq:bothprice. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Raw
open Fee Bill Flow
open scoped Matrix.Norms.L2Operator


open Real Decoder
variable {L T : Type} [Fintype L] [Fintype T] [Nonempty L] [Nonempty T]
variable [Field F] {e : Geometry F}
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform L)
local notation "Par" => (Draw.uniform T)

namespace Fault
variable [DecidableEq F] (S H : Scan F ι) (s : Slots e L T)
  (Q : L → Projectors B ι) (f : L → T → B → F)

open Hash
local notation "O" => (ordinary S H)
local notation "C" => (Channel.variance (primary H))

omit [DecidableEq F] in
/-- Verify the joint spectral hypotheses with the repeated ordinary view (eq:bothprice). -/
lemma joint (p : Oppose S H) (b : lossOp S ≤ Fee.s • O - Channel.reserve O O) :
    Channel.Joint O O C C (spent S) (D S (spent S)) := by
  have v := main_valid S H p
  have eq : 1-O = valueOp S (primary H) := sub_sub_cancel _ _
  refine ⟨ordinary_pos S H p,(ordinary_le S H p).trans ?_,ordinary_pos S H p,
    ordinary_le S H p,v.var_pos,?_,?_,spent_pos S,spent_le S,keep_comm S _ v,?_,?_⟩
  · simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (by norm_num [Fee.ε,Fee.scale,Fee.m,chi] : (1:ℝ) ≤ 1+Fee.ε)
      (zero_le_one : (0:Op ι) ≤ 1)
  · simpa only [sub_self,zero_pow (by norm_num : 2 ≠ 0),smul_zero,add_zero,one_smul]
      using smul_le_smul_of_nonneg_right m_lt.le v.var_pos
  · rw [eq]
    exact sub_le_sub le_rfl (view_square S _ v.herm v.remote)
  · rw [eq]
    exact (next_step S _ v).trans (add_le_add (add_le_add
      (smul_le_smul_of_nonneg_left b (sub_nonneg.mpr alpha_lt.le)) le_rfl) le_rfl)
  · rw [eq]
    exact open_first S _ v

/-- Price the spent effect using ordinary loss with the variance credit (eq:bothprice). -/
theorem full (p : Oppose S H) (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i))
    (h : ∀ w, free S (Q w)) :
    D S (spent S) ≤ (2*qP+qJ) • O - credit • C := by
  have j := joint S H p (order S H s Q f p g k h)
  refine (j.bothprice (main_valid S H p).var_pos.posSemidef.isHermitian.eq
    (D_pos S _ (spent_pos S)).posSemidef.isHermitian.eq).trans ?_
  rw [← sub_smul]
  exact sub_le_sub (smul_le_smul_of_nonneg_right (by
    norm_num [Fee.c,Fee.d,Fee.s,Fee.m,Fee.scale,Fee.r,lam,β,qP,qJ,chi,
      numerator,Scan.denominator,Prism.factor]) (ordinary_pos S H p)) le_rfl

#print axioms full
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
