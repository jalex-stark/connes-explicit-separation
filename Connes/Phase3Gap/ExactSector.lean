import Connes.Phase3Gap.Sectors
import Connes.BlockBias.Echo

/-! Keep separate costs on the sector for the approximate eigenvector,
individual commutators and individual surviving relations. -/
namespace MIPStar.Connes.Phase3Gap.ExactSector
open BlockBias Square Crest AltPort Matrix
noncomputable section
variable {d k : ℕ} {T : Rect d k} {η : ℝ} {V : U d} {W : U k}
set_option maxHeartbeats 1600000

theorem choose_sign (T : Rect d k) (V : U d) (n : 499/1000 ≤ size T) :
    ∃ u : U d, (u = V ∨ u = -V) ∧ 50/71 ≤ size (T + L u T) := by
  by_cases e : 50/71 ≤ size (T + L V T)
  · exact ⟨V,.inl rfl,e⟩
  refine ⟨-V,.inr rfl,?_⟩
  rw [L_neg, ← sub_eq_add_neg]
  have h := Sectors.parallelogram T (L V T)
  have a : size (L V T) = size T := by rw [L,size,rectHSNorm_unitary_mul]
  rw [a] at h
  apply (sq_le_sq₀ (by norm_num) (rectHSNorm_nonneg _ _)).mp
  have b := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (le_of_not_ge e) 2
  have c := pow_le_pow_left₀ (by norm_num) n 2
  linarith only [h,b,c]

def bump (a : ℕ) := (71*a+49)/50

theorem scaled (h : 0 ≤ η) (c : ℂ) (e : ‖c‖ ≤ 71/50) (a : ℕ)
    {v : ℝ} (t : v ≤ a*η) : ‖c‖*v ≤ bump a * η := by
  have z : 71*a ≤ 50*bump a := by unfold bump; omega
  have q : (71:ℝ)/50*a ≤ bump a := by
    have y : 71*(a:ℝ) ≤ 50*((bump a):ℝ) := by exact_mod_cast z
    linarith only [y]
  apply (mul_le_mul_of_nonneg_left t (norm_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right e (show 0 ≤ (a:ℝ)*η by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right q h

theorem crop {i j : ℕ} (h : 0 ≤ η) (n : 499/1000 ≤ size T)
    (m : Moves T η i V W) (p : Bound T η j (V*V) 1) :
    ∃ S : Rect d k, size S = 1 ∧
      (∀ {a b : ℕ} (x : U d) (y : U k), Moves T η a x y →
        Bound T η b (x*V) (V*x) → Moves S η (bump (a+(b+a))) x y) ∧
      (∀ {a : ℕ} (x y : U d), Bound T η a x y → Bound S η (bump (a+(a+2*i))) x y) ∧
      (Bound S η (bump j) V 1 ∨ Bound S η (bump j) V (-1)) := by
  obtain ⟨u,e,f⟩ := choose_sign T V n
  let Z := T + L u T
  have w : 50/71 ≤ size Z := f
  have t : 0 < size Z := by linarith only [w]
  let c : ℂ := ((size Z)⁻¹ : ℝ)
  have k : ‖c‖ = (size Z)⁻¹ := by
    rw [show c = (((size Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr t)]
  have l : ‖c‖ ≤ 71/50 := by
    rw [k, inv_le_iff_one_le_mul₀ t]
    linarith only [w]
  refine ⟨c • Z,?_,?_,?_,?_⟩
  · rw [size,rectHSNorm_smul,k]
    exact inv_mul_cancel₀ t.ne'
  · intro a b x y g z
    have q : AtVec T (b*η) (x*u) (u*x) := by
      rcases e with rfl|rfl
      · exact z
      · rw [AtVec,L_mul,L_mul,L_neg,L_neg,L,Matrix.mul_neg]
        rw [Bound,AtVec,L_mul,L_mul] at z
        exact Square.Close.neg z
    exact ((slide g q).scale c).mono
      (scaled h c l (a+(b+a)) (by push_cast; exact le_of_eq (by ring)))
  · intro a x y g
    obtain ⟨z,mz⟩ : ∃ z, Step (i*η) T T u z := by
      rcases e with rfl|rfl
      · exact ⟨W,m⟩
      · refine ⟨-W,?_⟩
        rw [Step,L_neg,R_neg]
        exact Square.Close.neg m
    exact ((retain g mz).scale c).mono
      (scaled h c l (a+(a+2*i)) (by push_cast; exact le_of_eq (by ring)))
  · have v : AtVec T (j*η) (u*u) 1 := by
      rcases e with rfl|rfl
      · exact p
      · rw [AtVec,L_mul,L_neg,L_neg,L,Matrix.mul_neg,neg_neg]
        rwa [Bound,AtVec,L_mul] at p
    have y := ((eigen v).scale c).mono (scaled h c l j le_rfl)
    change AtVec (c • Z) (bump j * η) u 1 at y
    rcases e with he|he
    · exact Or.inl (he ▸ y)
    · right
      rw [he] at y
      have b := y.neg
      rw [neg_neg] at b
      exact b

#print axioms crop
end
end MIPStar.Connes.Phase3Gap.ExactSector
