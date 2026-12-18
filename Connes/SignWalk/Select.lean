module

public import Connes.SignWalk.Budget

@[expose] public section
/-!
# The short signed test

After the common orbit estimate, keep the original one-letter
commutant correction for the marked generator. This costs 12 times
the energy root, independently of the length of the averaging walk.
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

open Inset (centered reverse)
open Block (Frame exists_frame weights central_resolution signed signed_unit)

theorem select (u : Regular p H A) (v : Regular p G D) (j : Fin 9) :
    ∃ (F : Frame A) (V s : UnitaryMatrix d), s.val ∈ D ∧ V*s = s*V ∧
      Near (12*p.energy) (G j)⁻¹ V ∧ F.D (V*s).valᴴ ≤ a^2 := by
  obtain ⟨F⟩ := exists_frame A
  obtain ⟨W⟩ := weights F
  obtain ⟨Q,hQ⟩ := central_resolution D
  obtain ⟨c,hc⟩ := centered Q W
  have hm := second_moment v hp.cap (tested hp hs hb t u v) Q hQ W c hc
  obtain ⟨V,hV,e⟩ := Direct.edit hp.toAdmissible v
  have hn : Near (12*p.energy) (word G [j]) (V j) := by
    simpa only [WordPush.cons,WordPush.nil,mul_one] using e j
  have hs := SignWalk.signed hp.toAdmissible t u v [j] hn (single_le hp hs hb)
  obtain ⟨σ,hl⟩ := reverse (Direct.signed_bound Q F (V j) (hV j) hs) W c
  have hu := signed_unit Q σ
  let s : UnitaryMatrix d := ⟨_,hu.2⟩
  exact ⟨F,V j,s,hu.1,Subtype.ext (hV _ _ hu.1),e j,
    (hl.trans (add_le_add le_rfl hm)).trans hp.lift⟩

end
end MIPStar.Connes.SignWalk
