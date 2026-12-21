import Deprecated.Connes.Phase3Obstruction.TwinBudget

/-!
Adapt SignWalk.Select and ATCutTwirl.Return.
The reverse projection estimate is unchanged.
-/
namespace MIPStar.Connes.Phase3Obstruction.Twin
open ShortWalk (power reach moment Tested second_moment)

open Crown AltPort ConnesALT ConnesRound ConnesSeven Matrix
open WordPush (word reach Inputs)
open Terminal (Profile Regular)
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {p₀ p : Profile} {d : ℕ} [NeZero d] {H : Fin 5 → UnitaryMatrix d}
    {G : Fin 9 → UnitaryMatrix d} {A D : StarSubalgebra ℂ (CMatrix d)} {a L : ℝ}
variable {precision : ℕ}
variable {β : ℝ} (hp : Budget precision p₀ p a L) (hs : β ≤ tiny (8+power precision)*p.energy) (hb : 0 ≤ β) (t : Inputs H G β)
include hp hs hb t

open Inset (centered reverse)
open Block (Frame exists_frame weights central_resolution signed signed_unit)

theorem select (u : Regular p₀ H A) (v : Regular p G D) (j : Fin 9) :
    ∃ (F : Frame A) (V s : UnitaryMatrix d), s.val ∈ D ∧ V*s = s*V ∧
      Near (12*p.energy) (G j)⁻¹ V ∧ F.D (V*s).valᴴ ≤ a^2 := by
  obtain ⟨F⟩ := exists_frame A
  obtain ⟨W⟩ := weights F
  obtain ⟨Q,hQ⟩ := central_resolution D
  obtain ⟨c,hc⟩ := centered Q W
  have hm := second_moment v hp.cap (tested hp hs hb t u v) Q hQ W c hc
  obtain ⟨V,hV,e⟩ := Direct.edit hp.full v
  have hn : Near (12*p.energy) (word G [j]) (V j) := by
    simpa only [WordPush.cons,WordPush.nil,mul_one] using e j
  have hs := Twin.signed hp.lamps t u v [j] hn (single_le hp hs hb)
  obtain ⟨σ,hl⟩ := reverse (Direct.signed_bound Q F (V j) (hV j) hs) W c
  have hu := signed_unit Q σ
  let s : UnitaryMatrix d := ⟨_,hu.2⟩
  exact ⟨F,V j,s,hu.1,Subtype.ext (hV _ _ hu.1),e j,
    (hl.trans (add_le_add le_rfl hm)).trans hp.lift⟩

theorem transport (u : Regular p₀ H A) (v : Regular p G D) (z : UnitaryMatrix d)
    {η : ℝ} (hz : ∀ i, disp (H i) z.val ≤ 3*η) (j : Fin 9) :
    ∃ Y ∈ A, matrixOpNorm Y ≤ 1 ∧ hsNorm ((ad (G j) z).val-Y) ≤
      p₀.price*(3*η) + 513*p.energy+p₀.distance + 17/12*a + 24*p.energy := by
  obtain ⟨F,V,s,hB,hc,hv,hf⟩ := select hp hs hb t u v j
  have nz := matrixOpNorm_unitary_le z
  obtain ⟨X,hx,nx,ex⟩ := rotate hp.lamps t u v s hB nz hz
  obtain ⟨Y,hy,ny,ey⟩ := ATCutTwirl.project F (V*s) hp.pos hf X hx nx
  have e : act (V*s)⁻¹ (act s z.val) = act V⁻¹ z.val := by
    rw [←act_mul,hc,_root_.mul_inv_rev,_root_.mul_assoc,inv_mul_cancel,mul_one]
  have l := triangle (act (V*s)⁻¹ (act s z.val)) (act (V*s)⁻¹ X) Y
  rw [←map_sub,act_norm,e] at l
  have g := hv.inv.action nz
  rw [inv_inv] at g
  refine ⟨Y,hy,ny,?_⟩
  change hsNorm (act (G j) z.val - Y) ≤ _
  have c : p₀.price ≤ 128 := by unfold Profile.price; linarith only [hp.lamps_cap]
  have j := mul_le_mul_of_nonneg_right c hb
  exact (triangle _ (act V⁻¹ z.val) _).trans (by
    linarith only [l,ex,ey,g,j,shift hp hs,hp.full.energy])

theorem marked (u : Regular p₀ H A) (v : Regular p G D) (z : UnitaryMatrix d)
    {η : ℝ} (hz : ∀ i, disp (H i) z.val ≤ 3*η) (hη : η ≤ tiny 15)
    (i : Fin 5) (j : Fin 9) :
    Near L (ad (H i) (ad (G j) z)) (ad (G j) z) := by
  obtain ⟨Y,hy,ny,l⟩ := transport hp hs hb t u v z hz j
  have e := Direct.single hp.lamps u hy ny i 5 (by norm_num) (by norm_num)
  change disp (H i) (ad (G j) z).val ≤ _
  exact (disp_change _ _ Y).trans (by
    linarith only [l,e,hp.bound,mul_le_mul_of_nonneg_left hη (Direct.price_pos hp.lamps).le])

#print axioms marked

end
end MIPStar.Connes.Phase3Obstruction.Twin
