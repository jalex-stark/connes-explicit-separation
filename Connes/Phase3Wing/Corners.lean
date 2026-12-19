import Connes.Phase3Wing.Micro

/-! Keep the four prices when combining directions. -/
namespace MIPStar.Connes.Phase3Wing.Quanta
open Square Matrix AltPort Trit Clip Cross Scene Balance
noncomputable section
variable {d k w : ℕ} {δ : ℝ} {T : Rect d k}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {p : Pin w} {i j : J} {F : Scene g}
set_option maxHeartbeats 2200000
set_option maxRecDepth 32768

theorem combine {u v : U d} (F : Scene g) (α : I → ℝ) (β : ℝ)
    (a : ∀ x, AtVec (F.corner x) (α x) u v) (b : 0 ≤ β)
    (h : (α 0)^2+(α 1)^2+((α 2)^2+(α 3)^2) ≤ β^2) :
    AtVec T β u v := by
  let Y := L u T - L v T
  have bound (x : I) : size (F.part x Y) ≤ α x := by
    have sub : F.part x Y = F.part x (L u T) - F.part x (L v T) := by
      rw [Scene.part,Scene.part,Scene.part,show Y = _ from rfl,Matrix.sub_mul,Matrix.sub_mul]
    rw [sub,Scene.part_L,Scene.part_L]
    exact a x
  have sq (x : I) := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (bound x) 2
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) b).mp
  rw [energy F]
  exact (add_le_add (add_le_add (sq 0) (sq 1)) (add_le_add (sq 2) (sq 3))).trans h

theorem collect (e : i ≠ j) (a : Micro.Paid F p i 0 7979312) (b : Micro.Paid F p i 1 7780240)
    (c : Micro.Paid F p i 2 8044176) (d : Micro.Paid F p i 3 7715376) :
    Slide T (15900000*δ) (g.u (F.addr j,0)) (g.u p) true := by
  let r : I → ℕ := ![7979312,7780240,8044176,7715376]
  have h : ∀ x, F.Direction p x (adj x i) (r x*δ) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  apply combine F (fun x => r x*δ+9216*δ)
  · intro x
    apply (F.orientation x j (g.u p)).mp
    rw [AtVec,L_mul,L_neg,L_mul]
    have k := h x j
    rw [Scene.turn _ _ e] at k
    exact k.of_negative.trans ((Square.Close.L (F.eigen x j) (g.u p)).neg.symm)
  · exact mul_nonneg (by norm_num) g.nonneg
  · rw [show r 0 = 7979312 from rfl,show r 1 = 7780240 from rfl,show r 2 = 8044176 from rfl,show r 3 = 7715376 from rfl]
    push_cast
    linarith only [sq_nonneg δ]

#print axioms collect
end
end MIPStar.Connes.Phase3Wing.Quanta
