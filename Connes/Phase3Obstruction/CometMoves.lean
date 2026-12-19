import Connes.Phase3Obstruction.CometLength

/-!
Each shear can have one large displacement, on a different lamp.
Keep the exceptional coordinate, and retain the original powers on
all the others. Use the commutator control of CenterMotion.
-/
namespace MIPStar.Connes.Phase3Obstruction.Comet
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges Motion)
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X Z : CMatrix d} {δ q : ℝ}

structure Shift (B : Six d) (δ q : ℝ) (X : CMatrix d) (u : UnitaryMatrix d) (i : Fin 5) : Prop where
  except : disp (ad u (B.H i)) X ≤ 146*q
  rest : ∀ j, j ≠ i → Near (5*δ) (ad u (B.H j)) (B.H j)

theorem fixed (g : Moves B δ) (i : Fin 5) (hi : i ≠ 3) :
    Near δ (ad B.t (B.H i)) (B.H i) := by
  apply Near.ad_self.mpr
  apply Near.ck_one.mp
  fin_cases i
  · exact g.ta
  · exact g.tb
  · exact g.tc
  · exact (hi rfl).elim
  · exact g.te

theorem source (g : Moves B δ) (hz : matrixOpNorm Z ≤ 1)
    (hd : 2048*δ ≤ q)
    (m : Motion B Z (60*cost B.powers X + 130000000*δ^2))
    (he : cost B.powers X ≤ 43*q^2) :
    disp (ad B.t (B.H 3)) Z ≤ 145*q := by
  have hp := g.cycle.pos
  have hq : 0 ≤ q := by linarith only [hd,hp]
  have u : disp (ck (ck B.c B.a) (ck B.b B.d1)) Z ≤ 1449/10*q := by
    unfold Motion at m
    apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
    linarith only [m,he,pow_le_pow_left₀ (show 0 ≤ 2048*δ by positivity) hd 2,
      pow_le_pow_left₀ (disp_pos _ _) (disp_ck (ck B.c B.a) (ck B.b B.d1) Z) 2,
      sq_nonneg (disp (ck B.c B.a) Z - disp (ck B.b B.d1) Z),sq_nonneg q]
  change disp (ad B.t B.d1) Z ≤ _
  linarith only [g.move.disp hz,u,hd,hq]

variable [NeZero d]
theorem rotated (g : Moves B δ) (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1)
    (hd : 2048*δ ≤ q) (he : cost B.powers X ≤ 43*q^2)
    (r : UnitaryMatrix d) (e : Equiv.Perm (Fin 5))
    (h : ∀ i, Near (2*δ) (ad r (B.H i)) (B.H (e i))) :
    Shift B δ q X (ad r B.t) (e 3) := by
  have eq (j : Fin 5) :
      ad (ad r B.t) (ad r (B.H j)) = ad r (ad B.t (B.H j)) := by
    unfold ad; group
  have b (j : Fin 5) := (h j).symm.conj (ad r B.t)
  simp only [eq] at b
  constructor
  · have t := source g ((act_op r⁻¹ X).le.trans hx) hd (Variance.rotate p hx r e h) he
    rw [disp_ad] at t
    linarith only [(b 3).disp hx,t,hd,g.cycle.pos]
  intro k hk
  obtain ⟨j,rfl⟩ := e.surjective k
  have a := (b j).trans (((fixed g j (fun z => hk (congrArg e z))).conj r).trans (h j))
  exact a.mono (le_of_eq (by ring))

theorem shifts (g : Moves B δ) (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1)
    (hd : 2048*δ ≤ q) (he : cost B.powers X ≤ 43*q^2) :
    Shift B δ q X B.t 3 ∧ Shift B δ q X B.u 4 ∧ Shift B δ q X B.v 2 := by
  refine ⟨⟨?_,?_⟩,rotated g p hx hd he B.r turn g.permutes,
    rotated g p hx hd he B.r⁻¹ turn.symm ?_⟩
  · exact (source g hx hd (Variance.direct p hx g.cycle.pos) he).trans
      (by linarith only [hd,g.cycle.pos])
  · exact fun i h => (fixed g i h).mono (by linarith only [g.cycle.pos])
  intro i
  have t := g.permutes (turn.symm i)
  rw [Equiv.apply_symm_apply] at t
  exact (Near.ad_inv.mp t).symm

#print axioms shifts
end MIPStar.Connes.Phase3Obstruction.Comet
