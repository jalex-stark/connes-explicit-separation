import Connes.Phase3Obstruction.Start
import Deprecated.Connes.CarryCut

/-! Declarations formerly in `Connes.Phase3Obstruction.Start` that no main theorem uses. -/

/-!
A joint allowance for the two charges in the first cut. The selection
argument specializes the layer formulas used by Weighted.pick. The
allowances here need only sum to less than the total mass.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted FiveSharp Hinge Matrix MeasureTheory
open Set (Ioi)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {ι : Type} [Fintype ι] {d : ℕ} [NeZero d] {B : Base d} {D : CMatrix d}

/-- The coefficient in Hinge.total_bound with the signed Carry test bound. -/
noncomputable def fee (n k : ℕ) : ℝ :=
  7*(k+1:ℝ)*(n+1:ℝ)*11*(2*(1524000*2)^2 + 8*((2*k+1:ℝ)*(720*(n:ℝ)+2)*4+4*14^2))

theorem totalFee {θ : ℝ} (u : Accel.Raw B D (2*θ)) (hd : IsSelfAdjoint D) (n k : ℕ) :
    Hinge.total B n k (D^2) ≤ fee n k * θ^2 := by
  apply (Hinge.total_bound (Carry.tested u) hd u.moveG n k).trans
  unfold Hinge.single fee
  have hb := u.bill_bound n
  have hw : 0 ≤ 7*(k+1:ℝ)*(n+1:ℝ)*11*8*(2*k+1:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left hb hw]

theorem start {k i p l r : ℕ}
    (h : Accel.Raw B D (2*tiny r)) (hd : IsSelfAdjoint D) (ha : hsNorm D = 1)
    (hs : (10:ℝ)*(2*(7*(2*tiny r))) / (tiny i)^2 +
      fee (2^18) k * (tiny r)^2 / (tiny p)^2 < 1) :
    ∃ P, Schedule B (2^18) P P k (i+1) p l ∧ 0 < hsNorm P ∧
      disp B.z P ≤ budget i (hsNorm P) := by
  let U : Option (Fin 9) → UnitaryMatrix d := fun j => j.elim B.z B.G
  have hu : ∀ j, disp (U j) D ≤ 7*(2*tiny r) := by
    rintro (_ | j)
    · exact h.z.trans (by linarith only [h.pos])
    · exact h.moveG j
  have hb := div_le_div_of_nonneg_right (totalFee h hd (2^18) k) (sq_nonneg (tiny p))
  obtain ⟨P,hp,hpos,hv,hq⟩ := jointPick (show IsHermitian D from hd) ha U hu
    (Hinge.total B (2^18) k) (fun X => Hinge.positive _ _ _ X) (tiny_pos i) (tiny_pos p)
      (by norm_num only [Fintype.card_option,Fintype.card_fin,Nat.cast_ofNat]; exact
        (add_le_add_right hb _).trans_lt hs)
  refine ⟨P,⟨hp,?_,Account.of_total hp.nonneg hq,?_⟩,hpos,hv none⟩
  · apply (cost_sup _ _ (fun j => hv (some j))).trans
    change budget i (hsNorm P) / 2 ≤ _
    linarith only [budget_double i (hsNorm P)]
  · rw [sub_self,hsNorm_zero]
    exact budget_nonneg _ hpos.le

/-- The comparison norm only needs enough slack to control the loose generator.
This is the last step of Carry.finish with the earlier exponents kept free. -/
theorem finish {n i p l z : ℕ} {P Q : CMatrix d}
    (h : Schedule B n P Q 0 i p l) (hp : 0 < hsNorm P)
    (hz : disp B.z P ≤ budget z (hsNorm P))
    (hi : 113 ≤ i) (ht : 114 ≤ p) (hl : 24 ≤ l) (hzg : 23 ≤ z) :
    ∃ k : ℕ, NeZero k ∧ ∃ U : Six k, U.Inputs (tiny 104) (tiny 15) := by
  have ha := hp.le
  have hb := hsNorm_nonneg Q
  have hs : 6*hsNorm P ≤ 8*hsNorm Q := by
    have t := hs_triangle Q P
    rw [hsNorm_sub_comm Q P] at t
    have e := h.near.trans (budget_le (n:=2) ha (by omega))
    rw [Weighted.budget, show tiny 2 = 1/4 by norm_num [tiny]] at e
    linarith only [t,e]
  have hd : hsNorm P ≤ 2*hsNorm Q := by linarith only [hs,hb]
  apply Weighted.project (n:=104) (m:=15) (B:=B) h.proj (by linarith only [hp,hd]) (by decide)
  · intro j
    apply (disp_le_sqrt B.G Q j (k:=6) (by norm_num) (by norm_num)).trans
    exact (mul_le_mul_of_nonneg_left (h.energy.trans (budget_le ha hi))
      (by norm_num : (0:ℝ) ≤ 6)).trans (six_budget hb hs 104)
  · apply (move_lipschitz B.z P Q).trans
    have he := (mul_le_mul_of_nonneg_left h.near (by norm_num : (0:ℝ) ≤ 2)).trans
      (budget_scale (k:=23) (m:=1) ha (by norm_num) hl)
    exact ((add_le_add hz he).trans (budget_sum (k:=22) ha hzg (by decide))).trans
      (change_scale hb hd (by decide))
  · intro j
    have t := h.mass.paid.at_start (budget_nonneg _ ha) h.proj.nonneg
      (sub_nonneg.mp h.proj.one_sub_nonneg)
    exact WeightedNear.mono (t (.inr (.inr j)))
      ((budget_scale (k:=111) (m:=3) ha (by norm_num) ht).trans
        (change_scale hb hd (by decide)))

#print axioms start
#print axioms finish
end MIPStar.Connes.Phase3Obstruction
