module

public import Connes.BlockWing.Next
public import Connes.Prism.Sound

@[expose] public section
/-! Combining the recovery stages before applying the directional program. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Crown Prism
open scoped MatrixOrder ComplexOrder
noncomputable section
variable {d k l w n t a b u : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

def Chain (s : Scheme l w) (f : Plan l w) (n a : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {X : Fin l → Obs d} {Q : Clip.Bits w k} {δ : ℝ},
    Feed s f T X Q δ → Opposed f T X δ → Layer s f n T X Q (2^a*δ)

theorem start (v : valid s f = true) : Chain s f 0 0 := by
  intro d k T X Q δ e _
  rw [pow_zero,one_mul]
  exact layer_zero v e

theorem Chain.extend (h : Chain s f n a) (v : valid s f = true) (r : StepTest s f n t) :
    Chain s f (n+1) (a+(t+33)) := by
  intro d k T X Q δ b o
  rw [add_comm a,pow_add,mul_assoc]
  exact step_layer v b o r (h b o) (le_mul_of_one_le_left b.nonneg (one_le_pow₀ (by norm_num)))

theorem instantiate (h : Chain s f n a) (e : complete f n = true) (b : Feed s f T X Q δ)
    (o : Opposed f T X δ) :
    ∃ g : Registers T Q (2^a*δ), Verified g s := by
  have z := h b o
  have u (y : Fin w) : Copy T (yes (Q y)) (2^a*δ) :=
    z.copy y (of_decide_eq_true (List.all_eq_true.mp e y (by simp)))
  unfold Copy at u
  choose P p r using u
  have v := z.raw
  rw [expand e] at v
  exact ⟨⟨z.nonneg,P,p,r⟩,of_raw _ v⟩

theorem rebuild {l₁ : ℕ} {s' : Scheme u w} (h : Chain s f n a) (e : complete f n = true)
    (v : Completes s s' t) (b : Feed s f T X Q (tiny (l₁+width t+a)))
    (o : Opposed f T X (tiny (l₁+width t+a))) :
    ∃ Z, Raw T Q Z (Fin.append s s') (tiny l₁) := by
  obtain ⟨g,x⟩ := instantiate h e b o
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

#print axioms rebuild
end
end MIPStar.Connes.BlockWing
