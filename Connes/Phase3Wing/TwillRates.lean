import Connes.Phase3Gap.Bridge

/-! Uniform question weights let us keep the squared budget across the grid,
including after the answers have been decoded. -/
namespace MIPStar.Connes.Phase3Wing.Twill
open Square Matrix AltPort Finset Mux Phase3Small Phase3Gap Crown
open Tradeoff.SingleRect (cut')
open Double (bitA bitB)
open Nine (twice)
noncomputable section
variable {d k : ℕ} {X Y A B Z W : Type} [Fintype X] [Fintype Y]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype Z] [Fintype W]
  {T : Rect d k} {δ : ℝ}

theorem sum_miss {G : Game X Y Z W} {r w : ℕ} (hp : 0 < G.total) (hw : G.total ≤ 2^w)
    (hu : ∀ x y, G.w x y = 1) {C : Corr X Y Z W} (hc : C.IsProb)
    (hs : 1 - G.winProb C ≤ tiny (r*2+w)) :
    (∑ x,∑ y, missProb G C x y) ≤ tiny r ^ 2 := by
  have v := Square.all_misses hp.ne' hc
  simp only [Game.μ,hu,div_mul_eq_mul_div,one_mul,← sum_div] at v
  have z := (div_le_iff₀ hp).mp (v.trans_le hs)
  rw [mul_comm] at z
  rw [tiny_pow,← tiny_shift (r*2) w]
  exact z.trans (mul_le_mul_of_nonneg_right hw (tiny_pos _).le)

structure Rates (g : Grid X Y)
    (P : X → Meter (I × A) d) (Q : Y → Meter (I × B) k) (T : Rect d k) (δ : ℝ) where
  u : X → Y → ℝ
  pos : 0 ≤ δ
  good : ∀ x y, 0 ≤ u x y
  energy : (∑ x,∑ y, u x y ^ 2) ≤ δ^2
  step : ∀ x y b, Square.Close (u x y)
    ((cut' (P x) (bitA (g.c y))).P b * T) (T * (cut' (Q y) (bitB (g.c y) (g.r x))).P b)

theorem initial (g : Grid X Y) (V : Test (X × I) (Y × I) A B)
    (F : X → Z → I × A) (H : Y → W → I × B)
    {G : Game X Y Z W} (hv : ∀ x y a b, G.V x y a b = g.check V x y (F x a) (H y b))
    {C : Corr X Y Z W} (hc : C.IsProb) (hd : 0 ≤ δ)
    (hm : (∑ x,∑ y, missProb G C x y) ≤ δ^2)
    (p : X → Meter Z d) (q : Y → Meter W k)
    (hr : ∀ x y i j, size ((p x).P i * T * (q y).P j)^2 = C x y i j) :
    let P' := fun x => (p x).post (F x)
    let Q' := fun y => (q y).post (H y)
    Errors full (g.check V) P' Q' T δ ∧ Nonempty (Rates g P' Q' T δ) := by
  have nn := Square.miss_nonneg (G:=G) hc
  refine ⟨⟨hd,?_⟩,⟨fun x y => Real.sqrt (missProb G C x y),hd,fun _ _ => Real.sqrt_nonneg _,?_,?_⟩⟩
  · intro U L _ _ _ _ x y _ f h a b bad
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) hd).mp
    rw [twice,twice,coarse_sq]
    apply le_trans _ ((Square.at_le nn x y).trans hm)
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [hr,hv]
    split
    · rename_i h₁
      rw [bad _ _ h₁.1 h₁.2, if_neg (by decide)]
    · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)
  · simpa only [Real.sq_sqrt (nn _ _)] using hm
  · intro x y s
    rw [cut',cut',twice,twice,twice,twice]
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (nn _ _)]
    apply parity_le _ _ _ _ _ s (hr x y)
    intro a b h
    rw [hv,Grid.check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1

variable {g : Grid X Y}
    {P : X → Meter (I × A) d} {Q : Y → Meter (I × B) k}

def cover (g : Grid X Y) : g.Covers full := ⟨fun _ _ => trivial,fun _ _ => trivial⟩

theorem Rates.links (s : Rates g P Q T δ) : Links full g P Q T δ := by
  refine ⟨s.pos,fun x y _ b => (s.step x y b).mono ?_⟩
  exact (sq_le_sq₀ (s.good _ _) s.pos).mp ((Square.at_le (f:=fun x y=>s.u x y ^ 2)
    (fun _ _ => sq_nonneg _) x y).trans s.energy)

#print axioms sum_miss
#print axioms initial
#print axioms Rates.links
end
end MIPStar.Connes.Phase3Wing.Twill
