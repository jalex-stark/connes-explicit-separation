import Connes.CarryCut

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

/-- Share the normalized mass between movement and one positive linear functional. -/
theorem jointPick (h : IsHermitian D) (hd : hsNorm D = 1)
    (U : ι → UnitaryMatrix d) {r : ℝ} (hu : ∀ i, disp (U i) D ≤ r)
    (F : CMatrix d →ₗ[ℝ] ℝ) (hp : ∀ X, 0 ≤ X → 0 ≤ F X)
    {x q : ℝ} (hx : 0 < x) (hq : 0 < q)
    (hjoint : Fintype.card ι * (2*r) / x^2 + F (D^2) / q^2 < 1) :
    ∃ P : CMatrix d, IsStarProjection P ∧ 0 < hsNorm P ∧
      (∀ i, disp (U i) P ≤ x*hsNorm P) ∧ F P ≤ (q*hsNorm P)^2 := by
  obtain ⟨ia,ha⟩ := mass_layer h
  obtain ⟨ib,hb⟩ := surface_layer h hd U hu
  obtain ⟨ic,hc⟩ := layer F h
  let S := matrixSquareSpectralCut D
  let b (s : ℝ) := surface U (S s) / x^2
  let c (s : ℝ) := F (S s) / q^2
  have ib' : IntegrableOn b (Ioi (0:ℝ)) := ib.div_const _
  have ic' : IntegrableOn c (Ioi (0:ℝ)) := ic.div_const _
  have ex : ∃ s : ℝ, b s + c s < hsNorm (S s)^2 := by
    by_contra! he
    have hi := integral_mono ia (ib'.add ic') he
    simp only [Pi.add_apply] at hi
    rw [ha,hd,one_pow, integral_add ib' ic'] at hi
    unfold b c S at hi
    rw [integral_div,integral_div,hc] at hi
    exact hjoint.not_ge (hi.trans (add_le_add_left
      (div_le_div_of_nonneg_right hb (sq_nonneg x)) _))
  obtain ⟨s,hs⟩ := ex
  have hs' : IsStarProjection (S s) := matrixSquareSpectralCut_isStarProjection h s
  have pb : 0 ≤ b s := div_nonneg (surface_nonneg _ _) (sq_nonneg _)
  have pc : 0 ≤ c s := div_nonneg (hp _ hs'.nonneg) (sq_nonneg _)
  have hnz : 0 < hsNorm (S s) := by
    apply (hsNorm_nonneg _).lt_of_ne
    intro e
    rw [← e] at hs
    linarith only [pb,pc,hs]
  refine ⟨S s,hs',hnz,?_,?_⟩
  · intro i
    apply (sq_le_sq₀ (disp_pos _ _) (mul_nonneg hx.le hnz.le)).mp
    rw [mul_pow, mul_comm]
    exact (surface_single U _ i).trans ((div_le_iff₀ (sq_pos_of_pos hx)).mp
      (show b s ≤ hsNorm (S s)^2 by linarith only [hs,pc]))
  · rw [mul_pow,mul_comm]
    exact (div_le_iff₀ (sq_pos_of_pos hq)).mp
      (show c s ≤ hsNorm (S s)^2 by linarith only [hs,pb])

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

#print axioms jointPick
#print axioms start
#print axioms finish
end MIPStar.Connes.Phase3Obstruction
