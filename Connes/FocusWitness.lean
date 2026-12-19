import Connes.FocusWords
import Connes.CrownWitness

/-! FOCUS §3. Renormalize the corner after recovering signed words.
Specialized from the square proof by focus_geometry.py. -/
namespace MIPStar.Connes.Square
open Matrix AltPort Win Finset
noncomputable section
open Crown
variable {d k : ℕ} {ε : ℝ} {T : Rect d k}

namespace Sharp
variable (g : Sharp T ε)

theorem size_le (i : I) : size (g.atC i) ≤ size (g.atC 0) + 32*ε := by
  have h := Close.bound (g.to_zero i)
  rwa [size,size,L,R,rectHSNorm_unitary_mul,rectHSNorm_mul_unitary] at h

theorem concentrated (ht : size T = 1) : 1/2 ≤ size (g.atC 0)+32*ε := by
  have v (i : I) : size ((g.p 0).P i*T) ≤ size (g.atC 0)+32*ε := by
    simpa only [atC,Obs.E,gray_gray] using g.size_le (gray i)
  have u := Energy.rows (g.p 0) T
  have e : size T ^ 2 ≤ ∑ _i : I, (size (g.atC 0)+32*ε)^2 := by
    rw [u]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (v i) 2
  rw [ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at e
  have h := (rectHSNorm_nonneg 1 _).trans (v 0)
  nlinarith only [h,e]

theorem origin_large (ht : size T = 1) (hε : 2048*ε ≤ 1) :
    31/64 ≤ size (g.atC 0) := by
  linarith only [g.concentrated ht,hε]

#print axioms origin_large
end Sharp

section
variable {n m d k b r : ℕ} {ε C : ℝ} {T : Rect d k} {c : Board n m}

def Focused (c : Board n m) (C : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ} (s : Attempt c T ε),
    ∃ (u : Fin 27 → U d) (v : Fin 27 → U k),
      (∀ i, Step (C*ε) s.Z s.Z (u i) (v i)) ∧
      ∀ i : Fin 41, AtVec s.Z (C*ε) (read u (words i)) (target (-1) i)

theorem Attempt.direct_witness (s : Attempt c T ε) (p : Focused c C) (ht : size T = 1)
    (hε : 2048*ε ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (g : (64/31*C)*ε ≤ θ) :
    Witness θ := by
  obtain ⟨u,v,h,f⟩ := p s
  have z : 31/64 ≤ size s.Z := s.frame.origin_large ht hε
  have w : 0 < size s.Z := by linarith only [z]
  let a : ℂ := ((size s.Z)⁻¹ : ℝ)
  have y : ‖a‖ = (size s.Z)⁻¹ := by
    rw [show a = (((size s.Z)⁻¹ : ℝ) : ℂ) from rfl,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w)]
  have q : ‖a‖ ≤ 64/31 := by
    rw [y,inv_le_iff_one_le_mul₀ w]
    linarith only [z]
  rw [mul_assoc] at g
  have l : ‖a‖ * (C*ε) ≤ θ :=
    (mul_le_mul_of_nonneg_left (show C*ε ≤ θ*(31/64) by linarith only [g])
      (norm_nonneg a)).trans (by
        linarith only [mul_le_mul_of_nonneg_right q hθ])
  refine ⟨d,k,a • s.Z,u,v,?_,?_,?_⟩
  · rw [rectHSNorm_smul,y]
    exact inv_mul_cancel₀ w.ne'
  · intro i
    exact ((h i).scale a).mono l
  · intro i
    rw [Matrix.sub_mul]
    exact ((f i).scale a).mono l

theorem focused_at (s : Attempt c T ε) (p : Focused c C) (hc : 64/31*C ≤ 2^b)
    (hb : 11 ≤ b) (ht : size T = 1) (hε : ε ≤ tiny (r+b)) : Witness (tiny r) := by
  apply s.direct_witness p ht _ (tiny_pos _).le
  · exact (mul_le_mul hc hε s.pos (by positivity)).trans (tiny_mul (by omega))
  · rw [show (2048:ℝ) = 2^11 by norm_num]
    exact (mul_le_mul_of_nonneg_left hε (by positivity)).trans
      ((tiny_mul (k:=0) (by omega)).trans (tiny_one 0))

#print axioms focused_at
end

end
end MIPStar.Connes.Square
