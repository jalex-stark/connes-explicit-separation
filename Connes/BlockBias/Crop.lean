module

public import Connes.BlockBias.Sector

@[expose] public section
/-! Keep a sector of mass at least one eighth, then normalize. -/
namespace MIPStar.Connes.BlockBias

open Square ThomGame.Analysis Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {η : ℝ} {V : U d} {W : U k}

def rate (η : ℝ) := 2097152 * η

theorem rate_nonneg (h : 0 ≤ η) : 0 ≤ rate η := mul_nonneg (by norm_num) h

private theorem scaled (h : 0 ≤ η) (c : ℂ) (e : ‖c‖ ≤ 8)
    {v : ℝ} (t : v ≤ 262144*η) : ‖c‖*v ≤ rate η := by
  unfold rate
  exact (price t (by positivity) (norm_nonneg _) e).trans (by ring_nf; exact le_rfl)

theorem crop (h : 0 ≤ η) (n : 1/8 ≤ size T)
    (m : Step (3*η) T T V W) (p : AtVec T (200000*η) (V*V) 1) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ x y, Step η T T x y → AtVec T (200100*η) (x*V) (V*x) →
        Step (rate η) S S x y) ∧
      (∀ x y, AtVec T (48*η) x y → AtVec S (rate η) x y) ∧
      (AtVec S (rate η) V 1 ∨ AtVec S (rate η) V (-1)) := by
  obtain ⟨u,e,f⟩ := choose T V
  let Z := T + L u T
  have w : 1/8 ≤ size Z := n.trans f
  have b : 0 < size Z := by linarith
  let a : ℂ := ((size Z)⁻¹ : ℝ)
  have j : ‖a‖ = (size Z)⁻¹ := by
    rw [show a = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b)]
  have l : ‖a‖ ≤ 8 := by
    rw [j, inv_le_iff_one_le_mul₀ b]
    linarith only [w]
  refine ⟨a • Z,?_,?_,?_,?_⟩
  · rw [size,rectHSNorm_smul,j]
    exact inv_mul_cancel₀ b.ne'
  · intro x y t c
    have d : AtVec T (200100*η) (x*u) (u*x) := by
      rcases e with rfl|rfl
      · exact c
      · rw [AtVec,L_mul,L_mul,L_neg,L_neg,L,Matrix.mul_neg]
        rw [AtVec,L_mul,L_mul] at c
        exact Square.Close.neg c
    exact ((slide t d).scale a).mono (scaled h a l (by linarith))
  · intro x y t
    obtain ⟨z,mz⟩ : ∃ z, Step (3*η) T T u z := by
      rcases e with rfl|rfl
      · exact ⟨W,m⟩
      · refine ⟨-W,?_⟩
        rw [Step,L_neg,R_neg]
        exact Square.Close.neg m
    exact ((retain t mz).scale a).mono (scaled h a l (by linarith))
  · have v : AtVec T (200000*η) (u*u) 1 := by
      rcases e with rfl|rfl
      · exact p
      · rw [AtVec,L_mul,L_neg,L_neg,L,Matrix.mul_neg,neg_neg]
        rwa [AtVec,L_mul] at p
    have t := ((eigen v).scale a).mono (scaled h a l (by linarith))
    change AtVec (a • Z) (rate η) u 1 at t
    rcases e with he|he
    · exact Or.inl (he ▸ t)
    · right
      rw [he] at t
      have k := t.neg
      rwa [neg_neg] at k

#print axioms crop
end
end MIPStar.Connes.BlockBias
