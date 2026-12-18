module

public import Connes.SixReturn.Generic

@[expose] public section
/-! FINITE2 §8. Generic reverse near-inclusion and propagation to a marked
commutator. The centralizer input has its own tolerance. -/
namespace MIPStar.Connes.SixReturn.Control

open Crown ThomGame.Analysis ConnesALT ConnesRound ConnesSeven Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {d h k : ℕ} [NeZero d] [NeZero h] [NeZero k]
    {a b p : ℝ} {H : Fin h → UnitaryMatrix d} {G : Fin k → UnitaryMatrix d}
    {A D : StarSubalgebra ℂ (CMatrix d)} (c : Control H G a b p)

include c

/-- Apply the two-algebra inequality to the corrected inverse generators. -/
theorem reverse (u : Regular H A) (v : Regular G D) (j : Fin k)
    (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (act (G j) X-Y) ≤ 2^28 * scale a b p := by
  obtain ⟨V,hV,e⟩ := c.edit v
  have z := c.positive
  obtain ⟨Y,hY,hy,m⟩ := Block.normalize A D V
    (r := 2^11 * scale a b p) (η := 2^11 * scale a b p) (γ := 2^25 * scale a b p)
    (by positivity) (by positivity) (by positivity) hV (c.forward u e)
    (c.nested u v) (c.test v e) j X hx hn
  have l := hs_le_iff.mpr ⟨m,by positivity⟩
  have t := (e j).inv.action hn
  rw [inv_inv] at t
  rw [← act_inv (V j) X] at l
  refine ⟨Y,hY,hy,(triangle _ _ Y).trans ((add_le_add t l).trans ?_)⟩
  linarith only [z]

/-- For arbitrary finite nonempty tuples, each translate of an approximate
centralizer element is again almost fixed by every entry of H. -/
theorem marked (u : Regular H A) (v : Regular G D)
    (z : UnitaryMatrix d) {ε : ℝ} (hz : ∀ i, disp (H i) z.val ≤ ε)
    (i : Fin h) (j : Fin k) :
    Near (2^30 * scale a b p + 2048*ε) (ad (H i) (ad (G j) z)) (ad (G j) z) := by
  obtain ⟨X,hx,nx,ex⟩ := u.to_alg (matrixOpNorm_unitary_le _) hz
  obtain ⟨Y,hy,ny,ey⟩ := c.reverse u v j X hx nx
  have l : hsNorm ((ad (G j) z).val-Y) ≤ 1024*ε + tol + 2^28 * scale a b p := by
    change hsNorm (act (G j) z.val - Y) ≤ _
    apply (triangle _ (act (G j) X) _).trans
    rw [← map_sub,act_norm]
    exact add_le_add ex ey
  have e := u.single hy ny i a c.root_bound.1 c.root_bound.2
  change disp (H i) (ad (G j) z).val ≤ _
  exact (disp_change _ _ Y).trans (by
    linarith only [l,e,c.bounds.1,c.bounds.2.1,c.positive])

#print axioms reverse
#print axioms marked

end
end MIPStar.Connes.SixReturn.Control
