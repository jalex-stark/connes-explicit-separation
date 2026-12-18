module

public import Connes.SignWalk.Select

@[expose] public section
/-!
# Rotate the test before projecting

An actual central sign s from the previous comparison commutes with
the corrected generator V. Apply the forward regularity bound directly
to s z s*. The reverse estimate on the resulting contraction uses (V s)*
and hence removes the sign exactly. This eliminates a second use of
the distance bound and the separate near-inclusion step.
-/
namespace MIPStar.Connes.SignWalk
open ShortWalk (power reach moment Tested second_moment)

open Crown ThomGame.Analysis ConnesALT ConnesRound ConnesSeven Matrix
open WordPush (word reach Inputs)
open Terminal (Profile Regular)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {p : Profile} {d : ℕ} [NeZero d] {H : Fin 5 → UnitaryMatrix d}
    {G : Fin 9 → UnitaryMatrix d} {A D : StarSubalgebra ℂ (CMatrix d)} {a L : ℝ}
variable {precision : ℕ}
variable {β : ℝ} (hp : Budget precision p a L) (hs : β ≤ tiny (8+power precision)*p.energy) (hb : 0 ≤ β) (t : Inputs H G β)
include hp hs hb t

theorem transport (u : Regular p H A) (v : Regular p G D) (z : UnitaryMatrix d)
    {η : ℝ} (hz : ∀ i, disp (H i) z.val ≤ 3*η) (j : Fin 9) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm ((ad (G j) z).val-Y) ≤
      p.price*(3*η) + 513*p.energy+p.distance + 2*a + 24*p.energy := by
  obtain ⟨F,V,s,hB,hc,hv,hf⟩ := select hp hs hb t u v j
  have nz := matrixOpNorm_unitary_le z
  obtain ⟨X,hx,nx,ex⟩ := rotate hp.toAdmissible t u v s hB nz hz
  obtain ⟨Y,hy,ny,ey⟩ := Inset.project F (V*s) hp.pos hf X hx nx
  have e : act (V*s)⁻¹ (act s z.val) = act V⁻¹ z.val := by
    rw [←act_mul,hc,_root_.mul_inv_rev,_root_.mul_assoc,inv_mul_cancel,mul_one]
  have l := triangle (act (V*s)⁻¹ (act s z.val)) (act (V*s)⁻¹ X) Y
  rw [←map_sub,act_norm,e] at l
  have g := hv.inv.action nz
  rw [inv_inv] at g
  refine ⟨Y,hy,ny,?_⟩
  change hsNorm (act (G j) z.val - Y) ≤ _
  have c : p.price ≤ 128 := by unfold Profile.price; linarith only [hp.cap]
  have j := mul_le_mul_of_nonneg_right c hb
  exact (triangle _ (act V⁻¹ z.val) _).trans (by
    linarith only [l,ex,ey,g,j,shift hp hs,hp.energy])

theorem marked (u : Regular p H A) (v : Regular p G D) (z : UnitaryMatrix d)
    {η : ℝ} (hz : ∀ i, disp (H i) z.val ≤ 3*η) (hη : η ≤ tiny 15)
    (i : Fin 5) (j : Fin 9) :
    Near L (ad (H i) (ad (G j) z)) (ad (G j) z) := by
  obtain ⟨Y,hy,ny,l⟩ := transport hp hs hb t u v z hz j
  have e := Direct.single hp.toAdmissible u hy ny i 5 (by norm_num) (by norm_num)
  change disp (H i) (ad (G j) z).val ≤ _
  exact (disp_change _ _ Y).trans (by
    linarith only [l,e,hp.bound,mul_le_mul_of_nonneg_left hη (Direct.price_pos hp.toAdmissible).le])

end
end MIPStar.Connes.SignWalk
