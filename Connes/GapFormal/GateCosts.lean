import Connes.GapFormal.GateSupport

/-! Dinur/paper/costdecode.tex and costgrove.tex. Triangle
inequality in the line mismatch seminorm and the active inner product. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 1400000

set_option synthInstance.maxSize 4096
open scoped Classical
namespace Grove
open HS Channel Wire Leakage Real
variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Gate
variable [DecidableEq ι] (d : Gate A B ι) (u v : ι → ℂ)

/-- The square root of mismatch satisfies the triangle inequality (sec:label). -/
lemma bad_add :
    √(d.bad (u+v)) ≤ √(d.bad u) + √(d.bad v) := by
  have g (w : ι → ℂ) : d.bad w = N₂ (root d.J_pos *ᵥ w) := by
    rw [sq_gram,Bridge.gram,root_star,root_sq]; rfl
  rw [g,g,g,mulVec_add]
  exact sqrt_le_iff.mpr ⟨by positivity,Stack.vector_add _ _⟩

/-- Moving the input changes root mismatch by at most its distance (sec:label). -/
lemma bad_move :
    √(d.bad u) ≤ √(d.bad v) + √(N₂ (u-v)) := by
  have k := d.bad_add v (u-v)
  rw [add_sub_cancel] at k
  exact k.trans (add_le_add le_rfl (sqrt_le_sqrt (d.bad_le _)))

/-- Separate the active mismatch into an inner product and a cutoff error (sec:label). -/
lemma active :
    d.bad v ≤ ip (d.J *ᵥ v) (v-d.M *ᵥ u) + h*√(d.bad v)*√(d.bad u) := by
  have b := le_sqrt_of_sq_le (cauchy (root d.J_pos *ᵥ v)
    (root d.J_pos *ᵥ (d.M *ᵥ u)))
  rw [sqrt_mul (sq_nonnegative _),ip_adj,root_star,mulVec_mulVec,root_sq,
    sq_gram,sq_gram,Bridge.gram,root_star,root_sq] at b
  have k := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (d.missed_mean u))
    (sqrt_nonneg (d.bad v))
  rw [sqrt_mul (sq_nonneg _),sqrt_sq h_pos.le] at k
  rw [ip_adj,d.J_pos.posSemidef.isHermitian.eq,mulVec_sub,ip_sub_r]
  unfold bad at *
  linarith only [b,k]

/-- Bound mismatch after averaging a decomposition into matched and error terms (sec:label). -/
lemma cutoff (U V : A → ι → ℂ) (e : ∀ a, d.test a *ᵥ V a = V a) :
    √(d.bad (d.p.mean (fun a => U a + V a + d.sampled u a))) ≤
      √(d.p.E fun a => N₂ (U a)) + √h*√(d.p.E fun a => N₂ (V a)) +
      h*√(d.bad u) := by
  have m (x y : A → ι → ℂ) :
      d.p.mean (fun a => x a+y a) = d.p.mean x+d.p.mean y := by
    simp only [Draw.mean,smul_add,sum_add_distrib]
  rw [m,m,expected]
  refine (d.bad_add _ _).trans (add_le_add ((d.bad_add _ _).trans
    (add_le_add (sqrt_le_sqrt ((d.bad_le _).trans (d.p.jensen U))) ?_)) ?_)
  · rw [← sqrt_mul h_pos.le]; exact sqrt_le_sqrt (d.supported V e)
  · simpa only [sqrt_mul (sq_nonneg _),sqrt_sq h_pos.le] using sqrt_le_sqrt (d.missed_mean u)

end Gate
#print axioms Gate.bad_move
#print axioms Gate.active
#print axioms Gate.cutoff
end Grove
end MIPStar.GapFormal.ScalePrice
