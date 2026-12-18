module

public import Connes.Prism.Panel
public import Connes.Cross.Sound

@[expose] public section
/-! A layer of supplied signs gives a complete system of registers
on the comparisons retained in that layer. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
noncomputable section
variable {d k l w n t : ℕ} {δ η : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}

structure Layer (s : Scheme l w) (f : Plan l w) (n : ℕ) (T : Rect d k)
    (X : Fin l → Obs d) (Q : Clip.Bits w k) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  raw : Raw T Q X (cut s f n) δ
  tested : ∀ y, (f y).stage ≤ n → Tested s T X y (Q y) δ
  copy : ∀ y, (f y).stage ≤ n → Copy T (yes (Q y)) δ

/-- The new branches are activated after anticommutation has been certified. -/
structure Feed (s : Scheme l w) (f : Plan l w) (T : Rect d k)
    (X : Fin l → Obs d) (Q : Clip.Bits w k) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  simple : ∀ y, (f y).stage = 0 → Tested s T X y (Q y) δ
  double : ∀ y i j p q n, f y = Lens.pair i j p q (n+1) → ∀ a,
    Square.Close a (weight (active (X i)+active (X j))*T) T →
      Tested s T X y (Q y) (δ+2*a)

theorem layer_zero (v : valid s f = true) (e : Feed s f T X Q δ) :
    Layer s f 0 T X Q δ := by
  have r : Raw T Q X (cut s f 0) δ := by
    apply read_raw
    intro u a
    obtain ⟨i,j⟩ := restrict_rules v a
    exact e.simple u.y (Nat.eq_zero_of_le_zero j) u i rfl
  exact ⟨e.nonneg,r,fun y t => e.simple y (Nat.eq_zero_of_le_zero t),fun y t =>
    mirror e.nonneg r (passed v _ (Nat.eq_zero_of_le_zero t))⟩

def standin (Q : Clip.Bits w k) (f : Plan l w) (n : ℕ) (i : Fin w) : Clip.Bits w k :=
  fun y => if (f y).stage ≤ n then Q y else Q i

theorem Layer.obtain_model (v : valid s f = true) (e : Layer s f n T X Q δ)
    (i : Fin w) (u : (f i).stage ≤ n) :
    ∃ g : Registers T (standin Q f n i) δ, Verified g (cut s f n) := by
  have t (y : Fin w) : Copy T (yes (standin Q f n i y)) δ := by
    dsimp only [standin]
    split
    next hy => exact e.copy y hy
    next => exact e.copy i u
  unfold Copy at t
  choose A p h using t
  refine ⟨⟨e.nonneg,A,p,h⟩,?_⟩
  intro j
  have a : (f (cut s f n j).key.1).stage ≤ n :=
    (valid.base v j).le.trans (Nat.zero_le _)
  refine ⟨X j,?_,fun t h => ?_⟩
  · simp only [Clip.read,standin,ite_eq_left a]
    exact (e.raw j).key
  · have q : (f t.1).stage ≤ n := of_decide_eq_true (List.mem_filter.mp h).2
    simp only [Clip.read,standin,ite_eq_left a,ite_eq_left q]
    exact (e.raw j).tests t h

def Releases (s : Scheme l w) (f : Plan l w) (n t : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} (g : Registers T Q δ),
    Verified g (cut s f n) → ∀ y i j p q, f y = Lens.pair i j p q (n+1) →
    Slide T (8*price δ (budget t)) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

def radius (t : ℕ) (δ : ℝ) := 2^(t+22)*δ

theorem released (v : valid s f = true) (e : Layer s f n T X Q δ)
    (c : Releases s f n t) {y : Fin w} {i j : Fin l} {p q : K}
    (a : f y = Lens.pair i j p q (n+1)) :
    Square.Close (radius t δ) (weight (active (X i)+active (X j))*T) T := by
  have b (u : Fin l) : (f (s u).key.1).stage ≤ n :=
    (valid.base v u).le.trans (Nat.zero_le _)
  obtain ⟨g,h⟩ := Layer.obtain_model v e _ (b i)
  have m := c g h _ _ _ _ _ a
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

#print axioms released
end
end MIPStar.Connes.Prism
