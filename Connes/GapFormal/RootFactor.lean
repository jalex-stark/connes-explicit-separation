import Connes.GapFormal.ReadCoarse

/-! Dinur/paper/costpacked.tex, conditioning before sampling the
challenge. The right projection can depend on that challenge. -/
noncomputable section
namespace MIPStar.GapFormal.HS
open Signal Image Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1200000

variable {ι κ τ θ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype θ]

open Real
variable {Z H P A B : Type} [Fintype Z] [Fintype H] [Fintype P] [DecidableEq P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq ι]
  {μ : Draw Z} {ν : Draw H} {f : Z → P → A} {g : H → P → B} {δ χ : ℝ}
  (C : Projectors P ι) (X : Op ι)


omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] [DecidableEq ι] in
/-- Root test against an incoming disagreement projector (sec:packed). -/
def OneHit (μ : Draw Z) (f : Z → P → A) (R : Z → A → Op ι) (T : P → Op ι)
    (δ : ℝ) : Prop :=
  ∀ p {τ : Type} [Fintype τ] (Y : Matrix τ ι ℂ),
    μ.E (fun z => sqF (Y*R z (f z p))) ≤ δ*sqF (Y*T p)

variable {R : Z → A → Op ι} {T : P → Op ι} (hd : 0 ≤ δ)
  (ht : ∀ i, Orth (T i)) (e : OneHit μ f R T δ)
include hd ht e

omit [Fintype P] [DecidableEq P] [Fintype A] [DecidableEq A] in
/-- The one-hit condition implies the required rarity of each reported event (sec:packed). -/
theorem OneHit.rare (hr : ∀ z a, Orth (R z a)) : Rare μ f R δ := by
  intro i Y
  have h := (e i Yᴴ).trans (mul_le_mul_of_nonneg_left (proj_right (ht i) _) hd)
  rw [adj] at h
  refine le_trans ?_ h
  apply μ.mono
  intro z
  rw [← adj (R z (f z i)*Y),conjTranspose_mul,(hr _ _).star]

omit [DecidableEq P] [Fintype A] [DecidableEq A] in
/-- Omitting the opposite readout leaves at most the rare-event fraction of the energy
(sec:packed). -/
theorem OneHit.omitted (Y : Matrix κ ι ℂ) :
    μ.E (fun z => ∑ i, sqF (Y*C.E i*R z (f z i))) ≤ δ*sqF Y := by
  rw [μ.sum]
  conv_rhs => rhs; rw [← resolve_r C Y]
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ =>
    (e i (Y*C.E i)).trans (mul_le_mul_of_nonneg_left (proj_right (ht i) _) hd)

variable [DecidableEq κ] (D : Z × H → Projectors (A × B) κ)

/-- Measured energy after grouping by both reports and imposing the challenge-dependent test
(sec:packed). -/
def corrected (C : Projectors P ι) (D : Z × H → Projectors (A × B) κ)
    (f : Z → P → A) (g : H → P → B) (R : Z → A → Op ι)
    (Y : Matrix κ ι ℂ) (z : Z × H) :=
  ∑ a : A × B, sqF ((D z).E a*Y*(coarse C (jointLabel f g z)).E a*R z.1 a.1)

/-- The off-diagonal cost is controlled by the root allowance and the joint collision term
(sec:packed). -/
theorem OneHit.off_cost (Y : Matrix κ ι ℂ) (hf : Collision μ f δ)
    (hg : Collision ν g χ) (hc : 0 ≤ χ) (hr : ∀ z a, Orth (R z a)) :
    (μ.product ν).E (corrected C D f g R Y) ≤ (δ+2*√(χ*δ))*sqF Y := by
  rw [add_mul]
  exact (coherent C Y hf hg hd hc hr (e.rare hd ht hr) D).trans
    (add_le_add_left (e.omitted C hd ht Y) _)

omit hd ht [DecidableEq P] in
/-- Charge the pinched contribution to incoming projections with the root probability factor
(sec:packed). -/
theorem OneHit.diag_cost {Y : Matrix κ ι ℂ} (p : Polar Y) (ν : Draw H) (g : H → P → B) :
    (μ.product ν).E (corrected C D f g R (p.V*pinch C p.X)) ≤
      δ*∑ i, sqF (C.E i*p.X*C.E i*T i) := by
  have hl (z : Z × H) : corrected C D f g R (p.V*pinch C p.X) z ≤
      ∑ i, sqF (C.E i*p.X*C.E i*R z.1 (f z.1 i)) := by
    let U := fun a : A × B => R z.1 a.1
    rw [show (∑ i, sqF (C.E i*p.X*C.E i*R z.1 (f z.1 i))) =
      ∑ a, sqF (pinch C p.X*(coarse C (jointLabel f g z)).E a*U a) from
      (diagonal_array C (jointLabel f g z) p.X U).symm]
    unfold corrected
    refine sum_le_sum fun a _ => ?_
    simp only [Matrix.mul_assoc,U]
    exact (proj_left (orth (D z) a) _).trans (left p.contract _)
  refine ((μ.product ν).mono hl).trans ?_
  rw [Draw.product_E]
  simp only [Draw.const,μ.sum,Finset.mul_sum]
  exact sum_le_sum fun i _ => e i _

#print axioms OneHit.rare
#print axioms OneHit.off_cost
#print axioms OneHit.diag_cost
end MIPStar.GapFormal.HS
