import Connes.BlockBias.Sector
import Connes.EnergyBlocks

/-! Keep the larger of the two sectors. The parallelogram identity gives
the gain needed to normalize the missing rotation law. -/
namespace MIPStar.Connes.Phase3Gap.Sectors
open BlockBias Square AltPort Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {η : ℝ} {V : U d} {W : U k}

theorem parallelogram (A B : Rect d k) :
    size (A+B)^2 + size (A-B)^2 = 2*size A^2 + 2*size B^2 := by
  simp only [Energy.gram,conjTranspose_add,conjTranspose_sub,Matrix.mul_add,
    Matrix.mul_sub,Matrix.add_mul,Matrix.sub_mul,Matrix.trace_add,Matrix.trace_sub,
    Complex.add_re,Complex.sub_re]
  ring

theorem larger (T : Rect d k) (V : U d) (n : 31/64 ≤ size T) :
    ∃ u : U d, (u = V ∨ u = -V) ∧ 2/3 ≤ size (T + L u T) := by
  by_cases e : 2/3 ≤ size (T + L V T)
  · exact ⟨V,.inl rfl,e⟩
  refine ⟨-V,.inr rfl,?_⟩
  rw [L_neg, ← sub_eq_add_neg]
  have h := parallelogram T (L V T)
  have a : size (L V T) = size T := by rw [L,size,rectHSNorm_unitary_mul]
  rw [a] at h
  apply (sq_le_sq₀ (by norm_num) (rectHSNorm_nonneg _ _)).mp
  have b := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (le_of_not_ge e) 2
  have c := pow_le_pow_left₀ (by norm_num) n 2
  linarith only [h,b,c]

def fee (η : ℝ) := 120000 * η

theorem fee_nonneg (h : 0 ≤ η) : 0 ≤ fee η := mul_nonneg (by norm_num) h

private theorem scaled (h : 0 ≤ η) (c : ℂ) (e : ‖c‖ ≤ 3/2)
    {v : ℝ} (t : v ≤ 80000*η) : ‖c‖*v ≤ fee η := by
  apply (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right e (show 0 ≤ 80000*η by positivity)).trans
  unfold fee
  exact le_of_eq (by ring)

theorem cut (h : 0 ≤ η) (n : 31/64 ≤ size T)
    (m : Step (3*η) T T V W) (p : AtVec T (79200*η) (V*V) 1) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ x y, Step η T T x y → AtVec T (79300*η) (x*V) (V*x) →
        Step (fee η) S S x y) ∧
      (∀ x y, AtVec T (13*η) x y → AtVec S (fee η) x y) ∧
      (AtVec S (fee η) V 1 ∨ AtVec S (fee η) V (-1)) := by
  obtain ⟨u,e,f⟩ := larger T V n
  let Z := T + L u T
  have w : 2/3 ≤ size Z := f
  have b : 0 < size Z := by linarith
  let a : ℂ := ((size Z)⁻¹ : ℝ)
  have j : ‖a‖ = (size Z)⁻¹ := by
    rw [show a = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr b)]
  have l : ‖a‖ ≤ 3/2 := by
    rw [j, inv_le_iff_one_le_mul₀ b]
    linarith only [w]
  refine ⟨a • Z,?_,?_,?_,?_⟩
  · rw [size,rectHSNorm_smul,j]
    exact inv_mul_cancel₀ b.ne'
  · intro x y t c
    have d : AtVec T (79300*η) (x*u) (u*x) := by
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
  · have v : AtVec T (79200*η) (u*u) 1 := by
      rcases e with rfl|rfl
      · exact p
      · rw [AtVec,L_mul,L_neg,L_neg,L,Matrix.mul_neg,neg_neg]
        rwa [AtVec,L_mul] at p
    have t := ((eigen v).scale a).mono (scaled h a l (by linarith))
    change AtVec (a • Z) (fee η) u 1 at t
    rcases e with he|he
    · exact Or.inl (he ▸ t)
    · right
      rw [he] at t
      have k := t.neg
      rwa [neg_neg] at k

#print axioms cut
end
end MIPStar.Connes.Phase3Gap.Sectors
