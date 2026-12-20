import Connes.GapFormal.WordStep

/-! Dinur/paper/costenergy.tex eq:wordtransfer. Iterate Cauchy
jointly with the remote factor. The factors are read in reverse order
on the two sides, so the cross term is exactly K raised to j. -/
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

open Decoder
variable (v : ι × κ → ℂ)
local notation "AL" => (Actor.left (ι:=ι) κ)
local notation "BR" => (Actor.right (κ:=κ) ι)

variable [Nonempty F] {S : Scan F ι} {R : Scan F κ} {f : A → Point F → F}
  (m : Player S f) (n : Player R f)
local notation "Pts" => (Draw.uniform (Point F))

variable (U V : ι × κ → ℂ) (T : Scan F ι) (H : Scan F κ)
local notation "aP" => (primary T)
local notation "bP" => (primary H)

variable (j : ℕ) (X : Op ι) (Y : Op κ)

/-- Move a left action across the inner product and collect the right factors (eq:wordtransfer). -/
lemma pull (Z : Op (ι × κ)) {D : Op ι} (h : 0 ≤ D) (B : Op κ) :
    ip U (((BR).op Y * ((AL).op D * (BR).op B) * Z) *ᵥ V) =
    ip ((AL).op D *ᵥ U) (((BR).op (Y*B)*Z) *ᵥ V) := by
  rw [ip_adj,((AL).positive h).posSemidef.isHermitian.eq,mulVec_mulVec,map_mul,
    ← Matrix.mul_assoc _ ((AL).op D) _,← (Actor.apart D Y).eq]
  simp only [Matrix.mul_assoc]

/-- Expand the cross term with one more agreement factor (eq:wordtransfer). -/
theorem step_cross :
    ip U (((BR).op Y * K T H^(j+1) * (AL).op X) *ᵥ V) =
    (Pts).E (fun z => ∑ a, ip ((AL).op (aP z a) *ᵥ U)
      (((BR).op (Y*bP z a)*K T H^j*(AL).op X) *ᵥ V)) := by
  rw [pow_succ',← Matrix.mul_assoc,Matrix.mul_assoc _ (K T H^j)]
  generalize K T H^j = W
  rw [K_eq]
  simp only [← m_left,← m_right,Matrix.mul_sum,Matrix.sum_mul,m_ip,sum_mulVec,ip_sum_r]
  refine Draw.cong _ fun z => sum_congr rfl fun a _ => ?_
  rw [primary,primary,pull U V Y _ (mean_pos T z a),← Matrix.mul_assoc]

/-- Bound the word cross term by the sum of the two iterated costs (eq:wordtransfer). -/
theorem word_cross (p : 0 ≤ X) :
    2*ip U (((BR).op Y * K T H^j * (AL).op X) *ᵥ V) ≤
    pair U (repeatL T j X) 1 + pair V X (repeatL H j (Yᴴ*Y)) := by
  induction j generalizing U Y with
  | zero =>
    rw [pow_zero,Matrix.mul_one,rep_zero,rep_zero]
    exact at_zero U V p Y
  | succ j ih =>
    rw [step_left,step_right,step_cross,← Draw.add,← Draw.scale]
    refine Draw.mono _ fun z => ?_
    rw [Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun a _ => ih _ _

#print axioms word_cross
end Grove
end MIPStar.GapFormal.ScalePrice
