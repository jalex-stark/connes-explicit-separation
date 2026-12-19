import Connes.Phase3Obstruction.FlintRates

/-! Use RayMoves with the improved lamp allowance. The two exceptional displacements now differ by only three units in the normalized scale. -/
namespace MIPStar.Connes.Phase3Obstruction.Flint
open AltPort Crown Crown.Grid Weighted Heat ConnesSeven Finset
open Variance (Bridges Motion)
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
variable {d : ℕ} {B : Six d} {X Z : CMatrix d} {δ q : ℝ}

open Comet (fixed)
open Ray (Regular)

structure Rel (B : Six d) (δ q : ℝ) (X : CMatrix d) (u : UnitaryMatrix d) (i : Fin 5) : Prop where
  except : disp (ad u (B.H i)) X ≤ 148*q
  rest : ∀ j, j ≠ i → Near (5*δ) (ad u (B.H j)) (B.H j)

theorem source (g : Regular B δ) (hz : matrixOpNorm Z ≤ 1)
    (hd : 1024*δ ≤ q)
    (m : Motion B Z (60*cost B.powers X + 130000000*δ^2))
    (he : cost B.powers X ≤ 43*q^2) :
    disp (ad B.t (B.H 3)) Z ≤ 295/2*q := by
  have hp := g.oa.pos
  have hq : 0 ≤ q := by linarith only [hd,hp]
  have u : disp (ck (ck B.c B.a) (ck B.b B.d1)) Z ≤ 1474/10*q := by
    unfold Motion at m
    apply (sq_le_sq₀ (disp_pos _ _) (by positivity)).mp
    linarith only [m,he,pow_le_pow_left₀ (show 0 ≤ 1024*δ by positivity) hd 2,
      pow_le_pow_left₀ (disp_pos _ _) (disp_ck (ck B.c B.a) (ck B.b B.d1) Z) 2,
      sq_nonneg (disp (ck B.c B.a) Z - disp (ck B.b B.d1) Z),sq_nonneg q]
  change disp (ad B.t B.d1) Z ≤ _
  linarith only [g.move.disp hz,u,hd,hq]

variable [NeZero d]
theorem rotated (g : Regular B δ) (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1)
    (hd : 1024*δ ≤ q) (he : cost B.powers X ≤ 43*q^2)
    (r : UnitaryMatrix d) (e : Equiv.Perm (Fin 5))
    (h : ∀ i, Near δ (ad r (B.H i)) (B.H (e i))) :
    Rel B δ q X (ad r B.t) (e 3) := by
  have eq (j : Fin 5) :
      ad (ad r B.t) (ad r (B.H j)) = ad r (ad B.t (B.H j)) := by
    unfold ad; group
  have b (j : Fin 5) := (h j).symm.conj (ad r B.t)
  simp only [eq] at b
  constructor
  · have t := source g ((act_op r⁻¹ X).le.trans hx) hd (Variance.rotate p hx r e (fun i => (h i).mono (by linarith only [g.oa.pos]))) he
    rw [disp_ad] at t
    linarith only [(b 3).disp hx,t,hd,g.oa.pos]
  intro k hk
  obtain ⟨j,rfl⟩ := e.surjective k
  have a := (b j).trans (((fixed g.moves j (fun z => hk (congrArg e z))).conj r).trans (h j))
  exact a.mono (le_of_eq (by ring))

theorem shifts (g : Regular B δ) (p : Bridges B δ) (hx : matrixOpNorm X ≤ 1)
    (hd : 1024*δ ≤ q) (he : cost B.powers X ≤ 43*q^2) :
    Rel B δ q X B.t 3 ∧ Rel B δ q X B.u 4 ∧ Rel B δ q X B.v 2 := by
  refine ⟨⟨?_,?_⟩,rotated g p hx hd he B.r turn g.permutes,
    rotated g p hx hd he B.r⁻¹ turn.symm ?_⟩
  · exact (source g hx hd (Variance.direct p hx g.oa.pos) he).trans
      (by linarith only [hd,g.oa.pos])
  · exact fun i h => (fixed g.moves i h).mono (by linarith only [g.oa.pos])
  intro i
  have t := g.permutes (turn.symm i)
  rw [Equiv.apply_symm_apply] at t
  exact (Near.ad_inv.mp t).symm

#print axioms shifts
end MIPStar.Connes.Phase3Obstruction.Flint
