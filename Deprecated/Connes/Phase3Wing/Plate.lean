import Deprecated.Connes.Phase3Wing.Layer

/-! A second group of activations proved from the first layer, with
access to the original raw comparisons for as-yet unmirrored signs. -/
namespace MIPStar.Connes.Phase3Wing
open Matrix AltPort Square Trit Clip Prism Cross BlockWing
noncomputable section
variable {d k l w n t r : ℕ} {δ : ℝ} {T : Rect d k} {Q : Clip.Bits w k}
  {X : Fin l → Obs d} {s : Scheme l w} {f : Plan l w} {g : Registers T Q δ}
set_option maxHeartbeats 1200000

theorem vanish (h : Scope s f 0 g X)
    (y : Fin w) (i j : Fin l) (p q u : Pin w)
    (a : f y = Lens.pair i j 0 0 2)
    (e : (s i).key = p) (b : (s j).key = u) (c : q ∈ (cut s f 0 i).tests)
    (d : Slide T (8*price δ t) (g.u q) (g.u u) true) :
    Vanishes T (129*price δ t) (g.u p) (g.u u) := by
  subst p
  subst u
  exact collapse g ((h.raw i).tests _ c) (h.raw j).key (h.opposed y i j 1 a) d

def LocalStep (s : Scheme l w) (f : Plan l w) (t : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {Q : Clip.Bits w k} {δ : ℝ} {X : Fin l → Obs d}
    (z : Fin w) (g : Registers T (standin Q f 0 z) δ), Verified g (cut s f 0) →
      Scope s f 0 g X → Raw T Q X s δ →
        ∀ y i j p q, f y = Lens.pair i j p q 2 →
          Slide T (8*price δ (budget t)) (g.u ((s i).key.1,0)) (g.u ((s j).key.1,0)) true

theorem local_copy (v : valid s f = true) (e : Layer s f 0 T X Q δ)
    (raw : Actual s T X Q δ) (c : LocalStep s f t)
    (y : Fin w) (h : (f y).stage = 2) :
    Copy T (yes (Q y)) (2^(t+17)*δ) := by
  obtain ⟨i,j,p,q,g⟩ := new_pair h
  have a := Clip.read_raw raw
  have b (u : Fin l) : (f (s u).key.1).stage ≤ 0 := (valid.base v u).le
  obtain ⟨l,u⟩ := Layer.obtain_model v e _ (b i)
  have o := BlockWing.from_rect v a e.nonneg
  have m := c _ l u ⟨standin_raw v e _,o⟩ a _ _ _ _ _ g
  have z := right_anti (s i).key (s j).key m
  simp only [Clip.read,standin,if_pos (b i),if_pos (b j)] at z
  have x := weight_transfer (active_proj (X i)) (active_proj (X j))
    (Clip.proj Q (s i).key) (Clip.proj Q (s j).key) (e.raw i).key (e.raw j).key
  have u : Square.Close (tolerance t δ) (weight (active (X i)+active (X j))*T) T :=
    (x.trans z).mono (by unfold tolerance; linarith)
  have r := valid.good v y
  rw [g,covers,Bool.and_eq_true,Bool.and_eq_true] at r
  have k := tested_port p ((a i).tests _ (of_decide_eq_true r.1.1))
    (Clip.proj Q _) (yes_proj (Q y))
  have b := tested_port q ((a j).tests _ (of_decide_eq_true r.1.2))
    (Clip.proj Q _) (yes_proj (Q y))
  rw [← seen_sum (X i) p,← seen_sum (X j) q] at u
  obtain ⟨P,r,x⟩ := activate k b e.nonneg (yes_proj (Q y)) u
  exact ⟨P,r,x.mono (mul_le_mul_of_nonneg_left (enough t e.nonneg) (by norm_num))⟩

theorem parallel (v : valid s f = true) (c : StepTest s f 0 r)
    (d : LocalStep s f t) (u : r ≤ t) : Route s f 2 (t+17) := by
  intro k j T X Q δ h raw
  have e := layer_zero v (straight h raw)
  have a := Phase3Wing.advance v e raw c
  have z := raw.mono (show δ ≤ 2^(t+17)*δ from
    le_mul_of_one_le_left h (one_le_pow₀ (by norm_num)))
  refine ⟨by positivity,z.cut v _,fun y _ => z.test y,?_⟩
  intro y active_level
  by_cases old : (f y).stage ≤ 1
  · obtain ⟨P,p,s⟩ := a.copy y old
    have u' := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.add_le_add_right u 17)) h
    exact ⟨P,p,s.mono (mul_le_mul_of_nonneg_left u' (by norm_num))⟩
  exact local_copy v e raw d y (by omega)

#print axioms parallel
end
end MIPStar.Connes.Phase3Wing
