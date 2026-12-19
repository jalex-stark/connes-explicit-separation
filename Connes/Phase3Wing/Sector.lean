import Connes.Phase3Wing.Bisect

/-! Square and sum the four directional estimates using the ordered
right-hand cuts. No commutation assumption on those cuts is needed. -/
namespace MIPStar.Connes.Phase3Wing.Balance
open Square AltPort Matrix Trit Clip Cross
noncomputable section
variable {d k w n : ℕ} {δ α : ℝ} {T : Rect d k}
  {Q : Clip.Bits w k} {g : Registers T Q δ}
  {F : Scene g} {p : Pin w} {i j : J}
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

theorem energy (F : Scene g) (Y : Rect d k) :
    size Y ^ 2 = (size (F.part 0 Y)^2 + size (F.part 1 Y)^2) +
      (size (F.part 2 Y)^2 + size (F.part 3 Y)^2) := by
  rw [pieces (yes_proj (Q (F.addr 0))) Y,
    pieces (yes_proj (Q (F.addr 1))) (Y*yes (Q (F.addr 0))),
    pieces (yes_proj (Q (F.addr 1))) (Y*(1-yes (Q (F.addr 0))))]
  rfl

theorem combine {u v : U d} (F : Scene g) (a : ∀ x, AtVec (F.corner x) α u v) :
    AtVec T (2*α) u v := by
  let Y := L u T - L v T
  have bound (x : I) : size (F.part x Y) ≤ α := by
    have sub : F.part x Y = F.part x (L u T) - F.part x (L v T) := by
      rw [Scene.part,Scene.part,Scene.part,show Y = _ from rfl,Matrix.sub_mul,Matrix.sub_mul]
    rw [sub,Scene.part_L,Scene.part_L]
    exact a x
  have n := (rectHSNorm_nonneg _ _).trans (bound 0)
  have sq (x : I) := pow_le_pow_left₀ (rectHSNorm_nonneg _ _) (bound x) 2
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (mul_nonneg (by norm_num) n)).mp
  rw [energy F]
  exact (add_le_add (add_le_add (sq 0) (sq 1)) (add_le_add (sq 2) (sq 3))).trans (by ring_nf; exact le_rfl)

theorem collect (e : i ≠ j) (a : Tick F p i 0 n) (b : Tick F p i 1 n)
    (c : Tick F p i 2 n) (d : Tick F p i 3 n) :
    Slide T (2*(price δ n+9216*δ)) (g.u (F.addr j,0)) (g.u p) true := by
  have h : ∀ x, F.Direction p x (adj x i) (price δ n) := by
    intro x
    fin_cases x
    · exact a
    · exact b
    · exact c
    · exact d
  apply combine F
  intro x
  apply (F.orientation x j (g.u p)).mp
  rw [AtVec,L_mul,L_neg,L_mul]
  have k := h x j
  rw [Scene.turn _ _ e] at k
  exact k.of_negative.trans ((Square.Close.L (F.eigen x j) (g.u p)).neg.symm)

#print axioms combine
#print axioms collect
end
end MIPStar.Connes.Phase3Wing.Balance
