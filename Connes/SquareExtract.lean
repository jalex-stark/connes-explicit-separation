module

public import Connes.SquareWords
public import Connes.CrownWitness

@[expose] public section
/-! LINEAR §2. Assemble all cycles at the same source and normalize the
single rectangular state before the common spectral cut. -/
namespace MIPStar.Connes.Square

open Crown ThomGame.Analysis Matrix
noncomputable section
variable {n m d k : ℕ} {ε C : ℝ} {T : Rect d k} {c : Board n m}

/-- A concrete reading certificate, with cost C in units of ε. -/
def CanRead (c : Board n m) (C : ℝ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ} (s : Trial c T ε),
    ∃ (u : Fin 27 → U d) (v : Fin 27 → U k),
      (∀ i, Step (C*ε) s.Z s.Z (u i) (v i)) ∧
      ∀ i : Fin 41, AtVec s.Z (1024*(C*ε)) (read u (words i)) (target (-1) i)

theorem Trial.witness (s : Trial c T ε) (p : CanRead c C) (ht : size T = 1)
    (hε : 256*ε ≤ 1) {θ : ℝ} (hθ : 0 ≤ θ) (g : 8192*(C*ε) ≤ θ) :
    Witness θ := by
  obtain ⟨u,v,h,f⟩ := p s
  have z : 1/8 ≤ size s.Z := s.frame.origin ht hε
  have w : 0 < size s.Z := by linarith only [z]
  let a : ℂ := ((size s.Z)⁻¹ : ℝ)
  have r : ‖a‖ = (size s.Z)⁻¹ := by
    rw [show a = (((size s.Z)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr w)]
  have q : ‖a‖ ≤ 8 := by
    rw [r, inv_le_iff_one_le_mul₀ w]
    linarith only [z]
  have b : ‖a‖ * (1024*(C*ε)) ≤ θ :=
    (mul_le_mul_of_nonneg_left (show 1024*(C*ε) ≤ θ/8 by linarith only [g])
      (norm_nonneg a)).trans (by
        linarith only [mul_le_mul_of_nonneg_right q hθ])
  refine ⟨d,k,a • s.Z,u,v,?_,?_,?_⟩
  · rw [rectHSNorm_smul,r]
    exact inv_mul_cancel₀ w.ne'
  · intro i
    exact ((h i).scale a).mono (by linarith only [b,hθ])
  · intro i
    rw [Matrix.sub_mul]
    exact ((f i).scale a).mono b

/-- Amplitude budget with b bits for the propagation cost. -/
def err (t b : ℕ) := tiny ((t+11)*2+(b+13))

theorem err_small (t b : ℕ) : 256 * err t b ≤ 1 := by
  rw [show (256:ℝ) = 2^8 by norm_num]
  exact (tiny_mul (k := 0) (by omega)).trans (tiny_one 0)

theorem no_trial {t b : ℕ} (p : CanRead c C) (hc : C ≤ 2^b)
    (g : Rigidity (tiny t)) (ht : size T = 1) (s : Trial c T (err t b)) : False := by
  apply no_witness_dyadic g
  apply s.witness p ht (err_small t b) (tiny_pos _).le
  have h := mul_le_mul_of_nonneg_right hc s.pos
  apply (mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 8192 by norm_num)).trans
  rw [← mul_assoc,show (8192:ℝ) = 2^13 by norm_num,← pow_add]
  unfold err
  apply tiny_mul
  omega

#print axioms Trial.witness
#print axioms no_trial

end
end MIPStar.Connes.Square
