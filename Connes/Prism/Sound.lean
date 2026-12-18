module

public import Connes.Prism.Path

@[expose] public section
/-! Amplitude budget and the rectangular game. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip Crown Pack
noncomputable section
variable {d k l w n m a h b j r i t u : ℕ} {T : Rect d k} {δ η : ℝ}
  {Q : Clip.Bits w k} {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def Excludes (s : Scheme l w) (f : Plan l w) (a : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {X : Fin l → Obs d} {Q : Clip.Bits w k},
    size T = 1 → Feed s f T X Q (tiny a) → False

def cost (r b t a : ℕ) := r+(b+13)+21+Cross.width t+a

theorem excludes {s' : Scheme u w} {g : Fin w → Probe (l+u)}
    {z : Guide (l+u) w n m} {c : Board n m} {p : Wire.Plan n w} {C : ℝ}
    (path : Path s f i a) (e : complete f i = true) (v : Cross.Completes s s' t)
    (x : supplied (Fin.append s s') g = true) (y : permits (Fin.append s s') z = true)
    (b₁ : enough (Fin.append s s') z c p = true) (b₂ : Wire.usable c = true)
    (hp : Arch.Reading c C) (hc : C ≤ 2^b) (a₀ : ¬ Witness (tiny r)) :
    Excludes s f (cost r b t a) := by
  intro d k T P Q ht ε
  obtain ⟨Y,y₀⟩ := replay path e v (l₁ := r+(b+13)+21) ε
  obtain ⟨w⟩ := bridge (tiny_pos _).le y₀ x y b₁
  obtain ⟨d',k',Z,hz,⟨q⟩⟩ := Wire.simulation w ht b₂
  apply a₀ (Arch.read_at q hp hc hz _)
  rw [← mul_assoc _ 640,← mul_assoc _ (3*640),← mul_assoc _ (25*(3*640))]
  exact (mul_le_mul_of_nonneg_right (show (32:ℝ)*(25*(3*640)) ≤ 2^21 by norm_num)
    (tiny_pos _).le).trans (tiny_mul (by omega))

theorem Feed.raise (b : Feed s f T X Q δ) (e : δ ≤ η) : Feed s f T X Q η :=
  ⟨b.nonneg.trans e,fun y t => (b.simple y t).mono e,fun y i j p q n t a u =>
    (b.double y i j p q n t a u).mono (add_le_add_left e _)⟩

theorem straight (n : 0 ≤ δ)
    (z : ∀ r ∈ rules s, ∀ i j, r.accept i j = false →
      size (face (X r.x) i*T*reply (Q r.y) j) ≤ δ) : Feed s f T X Q δ := by
  have e (y : Fin w) : Tested s T X y (Q y) δ := by
    intro r h w
    rw [← w]
    exact z r h
  refine ⟨n,fun y _ => e y,?_⟩
  intro y i j p q n g a b
  have u : 0 ≤ a := (rectHSNorm_nonneg _ _).trans b
  exact (e y).mono (by linarith)

#print axioms excludes
end
end MIPStar.Connes.Prism
