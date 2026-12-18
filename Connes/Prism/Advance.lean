module

public import Connes.Prism.Layer

@[expose] public section
/-! Advance the active layer after the designated auxiliary anticommutations. -/
namespace MIPStar.Connes.Prism

open Matrix ThomGame.Analysis Square Trit Clip MIPStar.Connes.Cross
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

theorem added (v : valid s f = true) (e : Layer s f n T X Q δ)
    (b : Feed s f T X Q η) (u : η ≤ δ) (c : Releases s f n t)
    (y : Fin w) (d : (f y).stage ≤ n+1) :
    Tested s T X y (Q y) (δ+2*radius t δ) := by
  by_cases h : (f y).stage ≤ n
  · exact (e.tested y h).mono (le_add_of_nonneg_right (by
      have := e.nonneg
      unfold radius
      positivity))
  obtain ⟨i,j,p,q,a⟩ := new_pair (show (f y).stage = n+1 by omega)
  exact (b.double y i j p q n a _ (released v e c a)).mono (add_le_add_left u _)

theorem inflated {t : ℕ} (h : 0 ≤ δ) :
    720*(δ+2*radius t δ)+radius t δ/10 ≤ 2^(t+33)*δ := by
  have u : δ ≤ 2^t * δ := le_mul_of_one_le_left h (one_le_pow₀ (by norm_num))
  unfold radius
  rw [pow_add,pow_add,mul_right_comm (2^t : ℝ),mul_right_comm (2^t : ℝ) (2^33)]
  linarith

theorem copied (v : valid s f = true) (e : Layer s f n T X Q δ)
    (c : Releases s f n t)
    (a : Raw T Q X (cut s f (n+1)) (δ+2*radius t δ))
    (y : Fin w) (h : (f y).stage = n+1) :
    Copy T (yes (Q y)) (2^(t+33)*δ) := by
  obtain ⟨i,j,p,q,g⟩ := new_pair h
  have z := released v e c g
  have r := valid.good v y
  rw [g,covers,Bool.and_eq_true,Bool.and_eq_true] at r
  have first : (y,p) ∈ (cut s f (n+1) i).tests :=
    List.mem_filter.mpr ⟨of_decide_eq_true r.1.1,by simp [h]⟩
  have last : (y,q) ∈ (cut s f (n+1) j).tests :=
    List.mem_filter.mpr ⟨of_decide_eq_true r.1.2,by simp [h]⟩
  have k := tested_port p ((a i).tests _ first) (Clip.proj Q _) (yes_proj (Q y))
  have b := tested_port q ((a j).tests _ last) (Clip.proj Q _) (yes_proj (Q y))
  rw [← seen_sum (X i) p,← seen_sum (X j) q] at z
  have zero := e.nonneg
  obtain ⟨P,r,x⟩ := activate k b (by unfold radius; positivity) (yes_proj (Q y)) z
  exact ⟨P,r,x.mono (by linarith only [inflated (t := t) zero])⟩

theorem advance (v : valid s f = true) (b : Feed s f T X Q η)
    (c : Releases s f n t) (e : Layer s f n T X Q δ) (h : η ≤ δ) :
    Layer s f (n+1) T X Q (2^(t+33)*δ) := by
  have zero := e.nonneg
  have pos : 0 ≤ radius t δ := by unfold radius; positivity
  have j := inflated (t := t) zero
  have u : δ+2*radius t δ ≤ 2^(t+33)*δ := by linarith
  have k := added v e b h c
  have r : Raw T Q X (cut s f (n+1)) (δ+2*radius t δ) := by
    apply read_raw
    intro x w
    obtain ⟨a,z⟩ := restrict_rules v w
    exact k x.y z x a rfl
  refine ⟨by positivity,fun i => (r i).mono u,fun y t => (k y t).mono u,?_⟩
  intro y w
  by_cases x : (f y).stage ≤ n
  · obtain ⟨P,p,i⟩ := e.copy y x
    exact ⟨P,p,i.mono (by linarith)⟩
  exact copied v e c r y (by omega)

#print axioms advance
end
end MIPStar.Connes.Prism
