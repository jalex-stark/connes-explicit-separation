import Connes.GapFormal.SeparateRead

/-! Dinur/paper/costtranscript.tex prop:correction and costdirect.tex
eq:Efull. For a fixed stage, pass from the full vector to the
agreeing part of the prefix vector on the joint image. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

namespace Forward

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {R E : Op ι}
  {z u v : ι → ℂ} {k T D U V : ℝ} {price : J → Penalty}

/-- Dropping the rejected part costs one rejection energy and one vector displacement
(prop:correction). -/
lemma split (h : Orth E) (a b : ι → ℂ) :
    N₂ (a-(1-E) *ᵥ b) ≤ N₂ (E *ᵥ a)+N₂ (a-b) := by
  have g := orth_complement h
  have he : E *ᵥ ((1-E) *ᵥ b) = 0 := by
    rw [sub_mulVec,one_mulVec,mulVec_sub,h.applied,sub_self]
  have hc := h.complement (a-(1-E) *ᵥ b)
  have hb := g.contract (a-b)
  rw [mulVec_sub,he,sub_zero] at hc
  have hd : (1-E) *ᵥ (a-(1-E) *ᵥ b) = (1-E) *ᵥ (a-b) := by
    rw [mulVec_sub,g.applied,mulVec_sub]
  rw [← hd,sub_mulVec,one_mulVec,mulVec_sub,he,sub_zero,hc] at hb
  linarith only [hb]

/-- Pay for a forward change followed by rejection with the prescribed loss and motion prices
(prop:correction). -/
theorem transfer (hr : Orth R) (he : Orth E) (hc : R*E = E*R) (hz : R *ᵥ z = z)
    (ht : Support k T) (hu : k ≤ 2) (hp : Funds price 1 (1/(k*T-1)) T)
    (hh : Penalty.projected ∈ Set.range price)
    (cu : Cost price (N₂ (z-u)) (N₂ (R *ᵥ (z-u))) U)
    (cv : Cost price (N₂ (z-v)) (N₂ (R *ᵥ (z-v))) V) :
    N₂ (v-(1-E) *ᵥ (R *ᵥ u)) ≤ T*(k*N₂ (E *ᵥ z)+(U+V)) := by
  let a := (1-E) *ᵥ (R *ᵥ u)
  have ha : R *ᵥ a = a := by
    unfold a
    rw [mulVec_mulVec,complement_comm hc,← mulVec_mulVec,hr.applied]
  have hs : R *ᵥ (z-a) = z-a := by rw [mulVec_sub,hz,ha]
  have e := projected_event hr (Orth.identity (ι:=ι))
    (by rw [Matrix.mul_one,Matrix.one_mul]) hs
    (t:=1/(k*T-1)+1) (by linarith only [ht.positive]) (v-a)
  rw [one_mulVec,one_mulVec,Moving.weight,add_sub_cancel_right,Support.inverse,
    sub_sub_sub_cancel_right] at e
  have f := split he z (R *ᵥ u)
  rw [show z-R *ᵥ u = R *ᵥ (z-u) by rw [mulVec_sub,hz]] at f
  have g := hp.use cv (sq_nonnegative _)
  have ht' := (ht.funds.pos.trans ht.funds.cost).le
  have hn := (sq_nonnegative _).trans cu.full
  change N₂ (v-a) ≤ _
  change N₂ (z-a) ≤ _ at f
  linarith only [e,g,mul_le_mul_of_nonneg_left (f.trans
    (add_le_add_right (cu.half hh) _)) (zero_lt_one.trans ht.pos).le,
    mul_le_mul_of_nonneg_right hu (mul_nonneg ht' hn)]

end Forward
#print axioms Forward.split
#print axioms Forward.transfer
end MIPStar.GapFormal.ScalePrice
