import Connes.Prism.Layer

/-! Advance the active layer after the designated auxiliary anticommutations. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square Trit Clip Cross
noncomputable section
variable {d k l w n t : ℕ} {δ η : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

theorem new_pair {y : Fin w} (e : (f y).stage = n+1) :
    ∃ i j p q, f y = Lens.pair i j p q (n+1) := by
  cases g : f y with
  | key _ _ => simp [g,Lens.stage] at e
  | pair i j p q u =>
    simp only [g,Lens.stage] at e
    exact ⟨i,j,p,q,by rw [e]⟩

theorem inflated {t : ℕ} (h : 0 ≤ δ) :
    720*(δ+2*radius t δ)+radius t δ/10 ≤ 2^(t+33)*δ := by
  have u : δ ≤ 2^t * δ := le_mul_of_one_le_left h (one_le_pow₀ (by norm_num))
  unfold radius
  rw [pow_add,pow_add,mul_right_comm (2^t : ℝ),mul_right_comm (2^t : ℝ) (2^33)]
  linarith

end
end MIPStar.Connes.Prism
