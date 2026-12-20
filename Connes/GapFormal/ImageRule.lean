import Connes.GapFormal.Penalty

/-! Dinur/paper/costexpose.tex, lem:exposed. Exact common positive quadrature
for the Gram, the entropy and every image price used in one proof. -/
noncomputable section
namespace MIPStar.GapFormal.Image
open Set MeasureTheory Connes.Dinur.BridgeLift
set_option maxHeartbeats 900000

variable {κ J : Type}

/-- A simultaneous rule on any prescribed finite list of penalties (lem:exposed). -/
structure ImageRule (s : κ → ℝ) (price : J → Penalty) extends EntropyRule s where
  image : ∀ k i, 0 ≤ s i →
    (∑ j, w j * (price k).entry (p j) (s i)) = s i * (price k).fee

/-- The nodes are shared across all questions, not chosen anew per effect (lem:exposed). -/
theorem image_rule [Fintype κ] [Fintype J] (s : κ → ℝ) (price : J → Penalty) :
    Nonempty (ImageRule s price) := by
  classical
  let d : κ → ℝ := fun i => if 0 < s i then s i else 1
  have hp (i : κ) : 0 < d i := by unfold d; split <;> positivity
  let f : ℝ → (Bool ⊕ J) × κ → ℝ := fun u i => Sum.elim
    (fun b => resolventKernel b (d i.2) u)
    (fun k => 2*u*(price k).entry (u^2) (d i.2)) i.1
  have hc : ContinuousOn f (Icc (0 : ℝ) 1) := by
    apply continuousOn_pi.mpr
    rintro ⟨b|k,i⟩
    · exact resolventKernel_continuous b (hp i)
    · exact (price k).continuous (hp i)
  obtain ⟨n, w, x, hw, hx, hi⟩ := finite_integral f hc
  let p : Fin n → ℝ := fun j => if x j = 0 then 1 else x j ^ 2
  refine ⟨⟨⟨⟨n, p, fun j => w j * (2 * x j), ?_, ?_, ?_⟩, ?_⟩, ?_⟩⟩
  · intro j
    unfold p
    split
    · exact ⟨zero_lt_one, le_rfl⟩
    · rename_i hj
      exact ⟨sq_pos_of_ne_zero hj, by nlinarith [(hx j).1, (hx j).2]⟩
  · intro j
    exact mul_nonneg (hw j) (mul_nonneg (by norm_num) (hx j).1)
  · intro i hsi
    have hd : d i = s i := if_pos hsi
    refine Eq.trans ?_ ((hi (.inl false,i)).trans ((square_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]
  · intro i hsi
    rcases hsi.eq_or_lt with hz | hs
    · simp [← hz, fee]
    have hd : d i = s i := if_pos hs
    refine Eq.trans ?_ ((hi (.inl true,i)).trans ((fee_integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj, f, resolventKernel]
    · simp [p, hj, f, hd, resolventKernel, mul_assoc]


  · intro k i hsi
    rcases hsi.eq_or_lt with hz | hs
    · simp [← hz, Penalty.entry]
    have hd : d i = s i := if_pos hs
    refine Eq.trans ?_ ((hi (.inr k,i)).trans (((price k).integral (hp i)).trans (by rw [hd])))
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j = 0
    · simp [hj,f]
    · simp [p,hj,f,hd,mul_assoc]

#print axioms image_rule
end MIPStar.GapFormal.Image
