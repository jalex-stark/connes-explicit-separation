module

public import Connes.Prism.Advance

@[expose] public section
/-! Combining the recovery stages before applying the directional program. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Crown
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k l w n t a b u : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def Path (s : Scheme l w) (f : Plan l w) (n a : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {X : Fin l → Obs d} {Q : Clip.Bits w k} {δ : ℝ},
    Feed s f T X Q δ → Layer s f n T X Q (2^a*δ)

theorem initial (v : valid s f = true) : Path s f 0 0 := by
  intro d k T X Q δ e
  rw [pow_zero,one_mul]
  exact layer_zero v e

theorem Path.extend (h : Path s f n a) (v : valid s f = true) (r : Releases s f n t) :
    Path s f (n+1) (a+(t+33)) := by
  intro d k T X Q δ b
  rw [add_comm a,pow_add,mul_assoc]
  exact advance v b r (h b) (le_mul_of_one_le_left b.nonneg (one_le_pow₀ (by norm_num)))

theorem arrive (h : Path s f n a) (e : complete f n = true) (b : Feed s f T X Q δ) :
    ∃ g : Registers T Q (2^a*δ), Verified g s := by
  have z := h b
  have u (y : Fin w) : Copy T (yes (Q y)) (2^a*δ) :=
    z.copy y (of_decide_eq_true (List.all_eq_true.mp e y (by simp)))
  unfold Copy at u
  choose P p r using u
  have v := z.raw
  rw [expand e] at v
  exact ⟨⟨z.nonneg,P,p,r⟩,of_raw _ v⟩

theorem spare (g : Registers T Q δ) (p : Pin w) (a : ℕ) :
    Made g a ⟨p,[]⟩ := by
  have t := g.left_proj p
  refine ⟨trit t t le_rfl,?_,?_⟩
  · rw [trit_act]
    exact (g.agree p).mono (by linarith only [price_base g.nonneg a,g.nonneg])
  · simp

theorem replay {l₁ : ℕ} {s' : Scheme u w} (h : Path s f n a) (e : complete f n = true)
    (v : Completes s s' t) (b : Feed s f T X Q (tiny (l₁+width t+a))) :
    ∃ Z, Raw T Q Z (Fin.append s s') (tiny l₁) := by
  obtain ⟨g,x⟩ := arrive h e b
  have r : ∀ i, Made g (budget t) (Fin.append s s' i) := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      rw [Fin.append_left]
      exact x.original j (budget t)
    · intro j
      rw [Fin.append_right]
      exact v g x j
  unfold Made at r
  choose Z z using r
  refine ⟨Z,fun i => (z i).mono ?_⟩
  rw [price_width,← mul_assoc,← pow_add]
  exact tiny_mul (by omega)

#print axioms replay
end
end MIPStar.Connes.Prism
