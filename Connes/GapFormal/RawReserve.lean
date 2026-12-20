import Connes.GapFormal.RawFloor

/-! costreuse.tex and costweighted.tex, eq:jointM. Convert ordinary full-line loss to the
terminal reserve. -/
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
/-- Compare the raw quadratic bound with the terminal coefficients (eq:jointM). -/
lemma scalar {x y z : ℝ} (a : 0 ≤ y) (b : y ≤ x)
    (c : (1-1/262144)*z ≤ 5*x - 4*y) :
    z ≤ (Fee.s*(1-Fee.m))*x - (K₀*(1-Fee.m)^2)*y := by
  norm_num [Fee.s,Fee.m,K₀,Fee.scale,chi,numerator,Scan.denominator,Prism.factor]
  linarith only [a,b,c]

/-- Expand the reserve when both loss arguments coincide (eq:jointM). -/
lemma reserve_identity (X : Op ι) :
    Fee.s • X - Channel.reserve X X =
      (Fee.s*(1-Fee.m)) • X - (K₀*(1-Fee.m)^2) • X^2 := by
  have h : X-Fee.m • X = (1-Fee.m) • X := by rw [sub_smul,one_smul]
  rw [Channel.reserve,h,pow_two,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul,
    ← pow_two,mul_assoc K₀,← pow_two]
  module

/-- Use ordinary failure for both losses in the joint leakage bound (eq:jointM). -/
theorem order (p : Oppose S H) (g : H.lines = e.lines)
    (k : ∀ w i, H.P (s.atPt w i) (s.prompt w i) = HS.coarse (Q w) (f w i))
    (h : ∀ w, free S (Q w)) :
    lossOp S ≤ Fee.s • ordinary S H - Channel.reserve (ordinary S H) (ordinary S H) := by
  have a := ordinary_pos S H p
  have b := a.posSemidef.isHermitian.eq
  rw [reserve_identity]
  apply form_le (lossOp_pos S).posSemidef.isHermitian.eq
    (by rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,conjTranspose_pow,
      star_trivial,star_trivial,b])
  intro v
  rw [lossOp_form,sub_mulVec,ip_sub_r,smul_mulVec,smul_mulVec,ip_smul_r,ip_smul_r,form_sq b]
  exact scalar (sq_nonnegative _) (Leakage.effect v a (ordinary_le S H p))
    (ceiling S H s Q f v g k h)

#print axioms order
end Fault
end Raw
end Grove
end MIPStar.GapFormal.ScalePrice
