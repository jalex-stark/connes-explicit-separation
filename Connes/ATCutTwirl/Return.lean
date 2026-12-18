module

public import Connes.SignWalk.Return
public import Connes.ATCutTwirl.Deviation

@[expose] public section
/-!
# Sharpened inverse projection for the signed return

Retain SignWalk's weighted selection and one-letter correction.
Use the two-frame deviation estimate on the reverse projection.
The rational coefficient 17/12 rounds up the square root of two.
-/
namespace MIPStar.Connes.ATCutTwirl
open ShortWalk (power reach moment Tested second_moment)

open Crown ThomGame.Analysis ConnesALT ConnesRound ConnesSeven Matrix
open WordPush (word reach Inputs)
open Terminal (Profile Regular)
open scoped Matrix.Norms.L2Operator
noncomputable section

structure Budget (k : ℕ) (p : Profile) (a : ℝ) (L : ℝ := 49/100) : Prop extends Direct.Admissible p where
  cap : p.factor ≤ 256
  pos : 0 ≤ a
  lift : SignWalk.backSq k p ≤ a^2
  bound : 5*p.energy + 2*(p.price*(3*tiny 15) + 513*p.energy+p.distance + 17/12*a + 24*p.energy) ≤ L

theorem Budget.core {k : ℕ} {p : Profile} {a L : ℝ} (hp : Budget k p a L) :
    SignWalk.Budget k p a (L+2*a) :=
  ⟨hp.toAdmissible,hp.cap,hp.pos,hp.lift,by linarith only [hp.bound,hp.pos]⟩

variable {p : Profile} {d : ℕ} [NeZero d] {H : Fin 5 → UnitaryMatrix d}
    {G : Fin 9 → UnitaryMatrix d} {A D : StarSubalgebra ℂ (CMatrix d)} {a L : ℝ}
variable {precision : ℕ}
variable {β : ℝ} (hp : Budget precision p a L) (hs : β ≤ tiny (8+power precision)*p.energy) (hb : 0 ≤ β) (t : Inputs H G β)
include hp hs hb t

omit hp hs hb t in
theorem project (F : Block.Frame A) (w : UnitaryMatrix d) (ha : 0 ≤ a)
    (hf : F.D w.valᴴ ≤ a^2) (X : CMatrix d) (hx : X ∈ A) (hn : matrixOpNorm X ≤ 1) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm (act w⁻¹ X - Y) ≤ 17/12*a := by
  have hu := Block.unit_adj w.prop
  refine ⟨Block.E A (act w⁻¹ X),Block.E_mem A _,
    Block.E_contract A ((act_op _ _).le.trans hn),hs_le_iff.mpr ⟨?_,by positivity⟩⟩
  have h : q (act w⁻¹ X - Block.E A (act w⁻¹ X)) ≤ 2 * F.D w.valᴴ := deviation F hu hx hn
  linarith only [h,hf,sq_nonneg a]

theorem transport (u : Regular p H A) (v : Regular p G D) (z : UnitaryMatrix d)
    {η : ℝ} (hz : ∀ i, disp (H i) z.val ≤ 3*η) (j : Fin 9) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm ((ad (G j) z).val-Y) ≤
      p.price*(3*η) + 513*p.energy+p.distance + 17/12*a + 24*p.energy := by
  obtain ⟨F,V,s,hB,hc,hv,hf⟩ := SignWalk.select hp.core hs hb t u v j
  have nz := matrixOpNorm_unitary_le z
  obtain ⟨X,hx,nx,ex⟩ := SignWalk.rotate hp.toAdmissible t u v s hB nz hz
  obtain ⟨Y,hy,ny,ey⟩ := project F (V*s) hp.pos hf X hx nx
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
    linarith only [l,ex,ey,g,j,SignWalk.shift hp.core hs,hp.energy])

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
end MIPStar.Connes.ATCutTwirl
