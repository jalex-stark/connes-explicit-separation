import Connes.Phase3Wing.TwillPayload

/-! Preserve a single sign of a copied question. On the third axis use
the product of the two sign operators, with the same two Bob witnesses. -/
namespace MIPStar.Connes.Phase3Wing.Heddle
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap
open Tradeoff.Single
open Double (bitA)
open Win (sign)
open Nine (twice)
open Twill (Echo)
noncomputable section
variable {a b n m d k : ℕ} {p : Plan a b n m} {c : Weft.Play n m}
  {T : Rect d k} {θ : ℝ} {r : Mask (Fin a) (Fin b)}
  {P : SlotA a → Meter I d} {Q : SlotB b → Meter I k} {v : p.Valid c}

def obs (A : Meter I d) : Obs d := A.obs id

theorem observed (A : Meter I d) (f : Bits) (i : Bool) :
    (obs A).pick (fun u => decide (f u = i)) = (A.post f).P i := by
  rw [obs,pick_obs,twice]
  rfl

theorem to_row {A : Meter I d} {B : Meter I k} {i j : J}
    (h : Square.Close θ ((A.post (bitA i)).P true * T) (T * (B.post (bitA j)).P true)) :
    Step (2*θ) T T ((obs A).row i) ((obs B).row j) := by
  rw [Step,L,R,Obs.row,Obs.row,Snap.signed,Snap.signed,observed,observed,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,
    Square.Close,sub_sub_sub_cancel_left,← smul_sub,size,rectHSNorm_smul,Complex.norm_ofNat,
    rectHSNorm_sub_comm]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem from_row {A B : Meter I d} {j : J}
    (h : AtVec T (8*θ) ((obs A).row j) ((obs B).row j)) :
    Square.Close (4*θ) ((A.post (bitA j)).P true * T) ((B.post (bitA j)).P true * T) := by
  rw [AtVec,L,L,Obs.row,Obs.row,Snap.signed,Snap.signed,observed,observed,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,
    Square.Close,sub_sub_sub_cancel_left,← smul_sub,size,rectHSNorm_smul,Complex.norm_ofNat,
    rectHSNorm_sub_comm] at h
  unfold Square.Close size
  unfold bitA
  linarith only [h]

theorem copy (t : Echo ((grid p c v).pass r) (p.board c) P Q T θ)
    (i : Fin n) (j : Fin m) (hj : j ∈ c.choices i) (extra : covers p r i j)
    (z : J) :
    Square.Close (4*θ) (((P (p.x i)).post (bitA z)).P true * T)
      (((P (p.pass i j)).post (bitA z)).P true * T) := by
  by_cases eq : p.pass i j = p.x i
  · rw [eq]
    exact (Square.Close.refl _).mono (by linarith only [t.pos])
  obtain ⟨hu,_,h⟩ := v.all i j hj
  obtain ⟨c0m,c0u,c1m,c1u,f0,f1⟩ := h.resolve_left eq
  obtain ⟨e0m,e0u,e1m,e1u⟩ := extra.2.resolve_left eq
  have m0 := to_row (t.read_bit e0m c0m (v.first i) (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 true)
  have m1 := to_row (t.read_bit e1m c1m (v.first i) (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 true)
  have u0 := to_row (t.read_bit e0u c0u hu (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 true)
  have u1 := to_row (t.read_bit e1u c1u hu (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 true)
  apply from_row
  fin_cases z
  · exact (m0.same u0).mono (by linarith only [t.pos])
  · exact (m1.same u1).mono (by linarith only [t.pos])
  · have k := (m0.comp m1).same (u0.comp u1)
    rw [Obs.row_mul,Obs.row_mul] at k
    exact k.mono (by linarith)

#print axioms copy
end
end MIPStar.Connes.Phase3Wing.Heddle
