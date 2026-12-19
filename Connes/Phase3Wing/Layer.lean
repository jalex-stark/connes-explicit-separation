import Connes.Phase3Wing.Port

/-! In a rectangular game all port comparisons are directly tested.
The new mirror therefore uses the original comparison errors even
when finding its range required a much more expensive identity. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Cross Crown Prism BlockWing
noncomputable section
variable {d k l w n t a u : ℕ} {δ η : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w}
set_option maxHeartbeats 1800000

def Actual (s : Scheme l w) (T : Rect d k) (X : Fin l → Obs d) (Q : Clip.Bits w k)
    (δ : ℝ) := ∀ r ∈ rules s, ∀ i j, r.accept i j = false →
      size (face (X r.x) i*T*reply (Q r.y) j) ≤ δ

theorem Actual.mono (e : Actual s T X Q δ) (h : δ ≤ η) : Actual s T X Q η :=
  fun r hr i j t => (e r hr i j t).trans h

theorem Actual.test (e : Actual s T X Q δ) (y : Fin w) : Tested s T X y (Q y) δ := by
  intro r hr he
  rw [← he]
  exact e r hr

theorem Actual.cut (e : Actual s T X Q δ) (v : valid s f = true) (n : ℕ) :
    Raw T Q X (Prism.cut s f n) δ := by
  apply read_raw
  intro r hr
  exact e r (restrict_rules v hr).1

theorem copy_new (v : valid s f = true) (e : Layer s f n T X Q δ)
    (raw : Actual s T X Q δ) (c : StepTest s f n t)
    (y : Fin w) (h : (f y).stage = n+1) :
    Copy T (yes (Q y)) (2^(t+17)*δ) := by
  obtain ⟨i,j,p,q,g⟩ := new_pair h
  have a := Clip.read_raw raw
  have z := release v e (BlockWing.from_rect v a e.nonneg) c g
  have r := valid.good v y
  rw [g,covers,Bool.and_eq_true,Bool.and_eq_true] at r
  have k := tested_port p ((a i).tests _ (of_decide_eq_true r.1.1))
    (Clip.proj Q _) (yes_proj (Q y))
  have b := tested_port q ((a j).tests _ (of_decide_eq_true r.1.2))
    (Clip.proj Q _) (yes_proj (Q y))
  rw [← seen_sum (X i) p,← seen_sum (X j) q] at z
  obtain ⟨P,r,x⟩ := activate k b e.nonneg (yes_proj (Q y)) z
  exact ⟨P,r,x.mono (mul_le_mul_of_nonneg_left (enough t e.nonneg) (by norm_num))⟩

theorem advance (v : valid s f = true) (e : Layer s f n T X Q δ)
    (raw : Actual s T X Q δ) (c : StepTest s f n t) :
    Layer s f (n+1) T X Q (2^(t+17)*δ) := by
  have h := e.nonneg
  have u : δ ≤ 2^(t+17)*δ := le_mul_of_one_le_left h (one_le_pow₀ (by norm_num))
  have next := raw.mono u
  refine ⟨by positivity,next.cut v _,fun y _ => next.test y,?_⟩
  intro y w
  by_cases old : (f y).stage ≤ n
  · obtain ⟨P,p,x⟩ := e.copy y old
    exact ⟨P,p,x.mono (mul_le_mul_of_nonneg_left u (by norm_num))⟩
  exact copy_new v e raw c y (by omega)

def Route (s : Scheme l w) (f : Plan l w) (n a : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {X : Fin l → Obs d} {Q : Clip.Bits w k} {δ : ℝ},
    0 ≤ δ → Actual s T X Q δ → Layer s f n T X Q (2^a*δ)

theorem initial (v : valid s f = true) : Route s f 0 0 := by
  intro d k T X Q δ h u
  rw [pow_zero,one_mul]
  exact layer_zero v (straight h u)

theorem Route.extend (h : Route s f n a) (v : valid s f = true) (c : StepTest s f n t) :
    Route s f (n+1) (a+(t+17)) := by
  intro d k T X Q δ h0 u
  rw [add_comm a,pow_add,mul_assoc]
  exact advance v (h h0 u) (u.mono (le_mul_of_one_le_left h0 (one_le_pow₀ (by norm_num)))) c

theorem registers (h : Route s f n a) (e : complete f n = true) (b : Actual s T X Q δ)
    (h0 : 0 ≤ δ) : ∃ g : Registers T Q (2^a*δ), Verified g s := by
  have z := h h0 b
  have copies (y : Fin w) : Copy T (yes (Q y)) (2^a*δ) :=
    z.copy y (of_decide_eq_true (List.all_eq_true.mp e y (by simp)))
  unfold Copy at copies
  choose A p u using copies
  have v := z.raw
  rw [expand e] at v
  exact ⟨⟨z.nonneg,A,p,u⟩,of_raw _ v⟩

theorem rebuild {l₁ : ℕ} {s' : Scheme u w} (h : Route s f n a) (e : complete f n = true)
    (v : Completes s s' t) (b : Actual s T X Q (tiny (l₁+width t+a))) :
    ∃ Z, Raw T Q Z (Fin.append s s') (tiny l₁) := by
  obtain ⟨g,x⟩ := registers h e b (tiny_pos _).le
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

#print axioms advance
#print axioms rebuild
end
end MIPStar.Connes.Phase3Wing
