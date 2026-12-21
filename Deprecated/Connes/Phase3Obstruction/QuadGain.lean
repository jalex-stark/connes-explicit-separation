import Connes.Phase3Obstruction.Quad
import Deprecated.Connes.Phase3Obstruction.Distance

/-!
Apply the quadrilateral estimate to the end of the channel. The
three shears and the pure rotation have distinct translated lengths.
Work directly with the squared length estimate of HeatPath.
-/
namespace MIPStar.Connes.Phase3Obstruction
open AltPort Crown Weighted Heat Finset
open scoped AltPort.CPCompat Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

variable {d n s : ℕ} [NeZero d] {B : Six d} {δ : ℝ}

theorem quadLengths (g : Control B δ s) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    let Y := B.channel n X
    let m := fun (i : Fin 4) => length B.powers n (act (B.G (Fin.natAdd 5 i))⁻¹ Y)
    length B.powers n Y ≤ 1830*tiny s ∧ m 0 ≤ 2600*tiny s ∧
      ∀ i, m i ≤ 15700*tiny s := by
  let Y := B.channel n X
  have hy : matrixOpNorm Y ≤ 1 := heat_op _ _ (rotate_op _ (heat_op _ _ hx))
  have hp := (tiny_pos s).le
  have he : Real.sqrt (cost B.powers Y) ≤ 15*tiny s := g.lamp_energy hn X hx
  have hs : speed B.H Y ≤ 99*tiny s := by
    apply (sq_le_sq₀ (speed_pos _ _) (by positivity)).mp
    rw [speed_sq]
    linarith only [quadLamps g.a.eq Y,cost_upper he,sq_nonneg (tiny s)]
  have hz {V : CMatrix d} (h : matrixOpNorm V ≤ 1) (u v : ℝ) (hv : 0 ≤ v)
      (m : 202*(1501/1000*u^2 + 1501/256^2) + 3276800 ≤ v^2)
      (h₁ : speed B.H V ≤ u*tiny s) : length B.powers n V ≤ v*tiny s := by
    apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    have speed := pow_le_pow_left₀ (speed_pos _ _) h₁ 2
    rw [speed_sq] at speed
    have hd := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 256)
      (g.a.order 0).pos) g.hd 2
    linarith only [speed,hd,mul_le_mul_of_nonneg_right m (sq_nonneg (tiny s)),
      seriesEstimate g.a V h,shortSquared hn g.u V h]
  refine ⟨?_,?_,?_⟩
  · apply (sq_le_sq₀ (length_pos _ _ _) (by positivity)).mp
    change length B.powers n Y ^ 2 ≤ _
    linarith only [shortSquared hn g.u Y hy,cost_upper he,sq_nonneg (tiny s)]
  · apply hz ((act_op _ _).le.trans hy) 100 2600 (by norm_num) (by norm_num)
    exact (g.m.rotate hy).trans (by linarith only [hs,g.hd,hp])
  · intro i
    apply hz ((act_op _ _).le.trans hy) 892 15700 (by norm_num) (by norm_num)
    exact (g.m.orbit hy i).trans (by linarith only [hs,g.hd,hp])

theorem quadCross (g : Control B δ s) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) (i : Fin 4) {L : ℝ} (hl : L ≤ 15700)
    (hm : length B.powers n (act (B.G (Fin.natAdd 5 i))⁻¹ (B.channel n X)) ≤ L*tiny s) :
    disp (B.G (Fin.natAdd 5 i)) (B.channel n X)^2 ≤
      312*(L+1930)*Real.sqrt (cost B.G X)*tiny s + 150000000*(tiny s)^2 := by
  have hp := (tiny_pos s).le
  have u := g.start hn X hx i
  have b := (Heat.reach hn g.a g.u g.v g.hd X hx).2
  unfold Heat.toll at b
  have w := add_le_add hm (quadLengths g hn X hx).1
  have t := mul_le_mul u b (length_pos _ _ _) (by positivity)
  have y := mul_le_mul b w (add_nonneg (length_pos _ _ _) (length_pos _ _ _)) (by positivity)
  have k := polar (B.G (Fin.natAdd 5 i)) (X:=B.half n X) (n:=n) (U:=B.powers)
  rw [Six.channel_eq] at y ⊢
  linarith only [k,t,y,pow_le_pow_left₀ (disp_pos _ _) u 2,sq_nonneg (tiny s),
    mul_le_mul_of_nonneg_right hl (sq_nonneg (tiny s))]

theorem quadGain (g : Control B δ s) (hn : n = 2^14) (X : CMatrix d)
    (hx : matrixOpNorm X ≤ 1) :
    cost B.G (B.channel n X) ≤
      500000*Real.sqrt (cost B.G X)*tiny s + 2^25*tiny s^2 := by
  let Y := B.channel n X
  have a := g.a.after (g.lamp_energy hn X hx)
  obtain ⟨_,x,t⟩ := quadLengths g hn X hx
  have u := add_le_add (quadCross g hn X hx 0 (by norm_num) x)
    (add_le_add (quadCross g hn X hx 1 le_rfl (t 1))
      (add_le_add (quadCross g hn X hx 2 le_rfl (t 2)) (quadCross g hn X hx 3 le_rfl (t 3))))
  have q := (Fin.sum_univ_add (a:=5) (b:=4) (fun i => disp (B.G i) Y ^ 2)).symm.trans
    (cost_sum B.G Y)
  have first (i : Fin 5) : B.G (Fin.castAdd 4 i) = B.H i := by fin_cases i <;> rfl
  have m (f : Fin 4 → ℝ) : ∑ i, f i = f 0 + (f 1 + (f 2 + f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,sum_empty,add_zero]; rfl
  rw [m] at q
  simp only [first,Nat.cast_ofNat] at q
  unfold totalFive at a
  dsimp only [Y] at q
  linarith only [q,a,u,sq_nonneg (tiny s),mul_nonneg (Real.sqrt_nonneg (cost B.G X)) (tiny_pos s).le]

end MIPStar.Connes.Phase3Obstruction
