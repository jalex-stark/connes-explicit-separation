import Deprecated.Connes.Phase3Obstruction.ScaleReach

/-!
Use independent tolerances on the two halves of the channel.
Only the lamp tolerance occurs in the final translated length.
-/
namespace MIPStar.Connes.Phase3Obstruction.Scale
open Variance (Bridges baseBridges sixBridges)
open Steep (Bound)
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem lengths (g : Control B δ s) (u₁ : Bound B.powers (tiny (s+1)))
    (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (s+1)) (lim₁ : s+1 ≤ 108) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    let Y := B.channel n X
    let m := fun (i : Fin 4) => length B.powers n (act (B.G (Fin.natAdd 5 i))⁻¹ Y)
    length B.powers n Y ≤ 840*tiny (s+1) ∧ m 0 ≤ 890*tiny (s+1) ∧
      ∀ i, m i ≤ 1360*tiny (s+1) := by
  let Y := B.channel n X
  have hy : matrixOpNorm Y ≤ 1 := heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  have hp := (tiny_pos (s+1)).le
  have he : cost B.powers Y ≤ 43*tiny (s+1)^2 := by
    change cost B.powers (B.channel n X) ≤ _
    rw [Six.channel_eq]
    exact Steep.heatSquared (by omega) u₁ lim₁ (rotate_op _ (heat_op _ _ hx))
  have hs : speed B.H Y ≤ 44*tiny (s+1) := by
    apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
    rw [speed_sq]
    linarith only [quadLamps g.a.eq Y,he,sq_nonneg (tiny (s+1))]
  have hz {V : CMatrix d} (h : matrixOpNorm V ≤ 1) (u v : ℝ) (hv : 0 ≤ v)
      (m : 44*(96/100*u^2 + 22000/256^2) + 688128 ≤ v^2)
      (h₁ : speed B.H V ≤ u*tiny (s+1)) : length B.powers n V ≤ v*tiny (s+1) := by
    apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    have speed := pow_le_pow_left₀ (speed_pos _ _) h₁ 2
    rw [speed_sq] at speed
    have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
      (g.a.order 0).pos) (show 256*δ ≤ tiny (s+1) by linarith only [hd₁,(g.a.order 0).pos]) 2
    linarith only [speed,hd,mul_le_mul_of_nonneg_right m (sq_nonneg (tiny (s+1))),
      compactSeries g.a V h, Steep.shortSquared hn u₁ V h]
  refine ⟨?_,?_,?_⟩
  · apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    change length B.powers n Y ^ 2 ≤ _
    linarith only [Steep.shortSquared hn u₁ Y hy,he,sq_nonneg (tiny (s+1))]
  · apply hz ((act_op _ _).le.trans hy) 45 890 (by norm_num) (by norm_num)
    exact (g.m.rotate hy).trans (by linarith only [hs,hd₁,hp,g.a.order 0 |>.pos])
  · intro i
    apply hz ((act_op _ _).le.trans hy) 165 1360 (by norm_num) (by norm_num)
    have e := Bend.orbit g.m p hy (q:=tiny (s+1)/2)
      (by linarith only [hd₁]) (by linarith only [hs,hp])
      (by linarith only [he,sq_nonneg (tiny (s+1))]) i
    linarith only [e]

theorem gain (g : Control B δ s) (v₁ : Shift B.shears (tiny s)) (u₁ : Bound B.powers (tiny (s+1)))
    (p : Bridges B δ) (hd₁ : 2048*δ ≤ tiny (s+1)) (lim₁ : s+1 ≤ 108) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) (c : ℕ)
    (b : length B.powers n (B.half n X) ≤ c*Real.sqrt (cost B.G X) + 2200*tiny s) :
    cost B.G (B.channel n X) ≤
      150*(c:ℝ)*Real.sqrt (cost B.G X)*tiny s + 400000*tiny s^2 := by
  let Y := B.channel n X
  have a := g.a.after (g.lamp_energy hn X hx)
  obtain ⟨_,x,t⟩ := lengths g u₁ p hd₁ lim₁ hn X hx
  have he : 2*tiny (s+1) = tiny s := by simpa only [pow_one] using tiny_shift s 1
  have x1 := cross g v₁ hn X hx c b 0 (L:=445) (by norm_num) (by linarith only [x,he,tiny_pos s])
  have t1 (i) := cross g v₁ hn X hx c b i (L:=680) (by norm_num) (by linarith only [t i,he])
  have u := add_le_add x1 (add_le_add (t1 1) (add_le_add (t1 2) (t1 3)))
  have q := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m] at q
  simp only [first,Nat.cast_ofNat] at q
  unfold totalFive at a
  dsimp only [Y] at q
  linarith only [q,a,u,sq_nonneg (tiny s),mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) (mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos s).le)]

#print axioms gain
end MIPStar.Connes.Phase3Obstruction.Scale
