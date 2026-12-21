import Connes.Prism.Panel
import Connes.Cross.Sound

/-! A layer of supplied signs gives a complete system of registers
on the comparisons retained in that layer. -/
namespace MIPStar.Connes.Prism

open Matrix AltPort Square Trit Clip Cross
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
  · simp only [Clip.read,standin,if_pos a]
    exact (e.raw j).key
  · have q : (f t.1).stage ≤ n := of_decide_eq_true (List.mem_filter.mp h).2
    simp only [Clip.read,standin,if_pos a,if_pos q]
    exact (e.raw j).tests t h

def radius (t : ℕ) (δ : ℝ) := 2^(t+22)*δ

end
end MIPStar.Connes.Prism
