module

public import Connes.BlockWing.Pair
public import Connes.Prism.Advance

@[expose] public section
/-! Extend the earlier staged decoder by retaining conflicts between two
conditional readings even before the reported sign has a mirror. -/
namespace MIPStar.Connes.BlockWing

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross Prism
noncomputable section
variable {d k l w n t : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w} {g : Registers T Q δ}

structure Scope (s : Scheme l w) (f : Plan l w) (n : ℕ)
    (g : Registers T Q δ) (X : Fin l → Obs d) : Prop where
  raw : Raw T Q X (cut s f n) δ
  opposed : Opposed f T X δ

theorem Scope.vanish (h : Scope s f n g X)
    (y : Fin w) (i j : Fin l) (p q r : Pin w)
    (a : f y = Lens.pair i j 0 0 (n+1))
    (e : (s i).key = p) (b : (s j).key = r) (c : q ∈ (cut s f n i).tests)
    (d : Slide T (8*price δ t) (g.u q) (g.u r) true) :
    Vanishes T (129*price δ t) (g.u p) (g.u r) := by
  subst p
  subst r
  exact collapse g ((h.raw i).tests _ c) (h.raw j).key (h.opposed y i j n a) d

def StepTest (s : Scheme l w) (f : Plan l w) (n t : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} {X : Fin l → Obs d}
    (g : Registers T Q δ), Verified g (cut s f n) → Scope s f n g X →
      ∀ y i j p q, f y = Lens.pair i j p q (n+1) →
        Slide T (8*price δ (budget t)) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

theorem simple {n t : ℕ} (h : Releases s f n t) : StepTest s f n t := by
  intro d k T Q δ X g e _
  exact h g e

theorem standin_raw (v : valid s f = true) (e : Layer s f n T X Q δ)
    (i : Fin w) : Raw T (standin Q f n i) X (cut s f n) δ := by
  intro j
  have a : (f (cut s f n j).key.1).stage ≤ n :=
    (valid.base v j).le.trans (Nat.zero_le _)
  refine ⟨?_,fun t h => ?_⟩
  · simp only [Clip.read,standin,ite_eq_left a]
    exact (e.raw j).key
  · have q : (f t.1).stage ≤ n := of_decide_eq_true (List.mem_filter.mp h).2
    simp only [Clip.read,standin,ite_eq_left a,ite_eq_left q]
    exact (e.raw j).tests t h

theorem freed (v : valid s f = true) (e : Layer s f n T X Q δ)
    (o : Opposed f T X δ) (c : StepTest s f n t) {y : Fin w} {i j : Fin l} {p q : K}
    (a : f y = Lens.pair i j p q (n+1)) :
    Square.Close (radius t δ) (weight (active (X i)+active (X j))*T) T := by
  have b (u : Fin l) : (f (s u).key.1).stage ≤ n :=
    (valid.base v u).le.trans (Nat.zero_le _)
  obtain ⟨g,h⟩ := Layer.obtain_model v e _ (b i)
  have m := c g h ⟨standin_raw v e _,o⟩ _ _ _ _ _ a
  have z := anti_on_right (s i).key (s j).key
    (show 0 ≤ 8*price δ (budget t) by have := e.nonneg; unfold price; positivity) m
  simp only [Clip.read,standin,ite_eq_left (b i),ite_eq_left (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  refine (x.trans z).mono ?_
  have j := price_width δ t
  rw [width,show 27+t = t+22+5 by omega,pow_add _ _ 5] at j
  have u := price_base e.nonneg (budget t)
  unfold radius
  linarith only [j,u,e.nonneg]

#print axioms freed
end
end MIPStar.Connes.BlockWing
