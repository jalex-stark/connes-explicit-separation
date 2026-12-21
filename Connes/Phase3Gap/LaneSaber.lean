import Connes.Phase3Gap.LaneSaberLinks
import Connes.BlockBias.SaberVector

/-! Same Saber table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneSaber
open LaneSaber
open Square Win Saber
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

variable {G : Type} [Group G]

def fee : Fin 20 → ℕ
  | 0 => 28
  | 1 => 85
  | 2 => 92
  | 3 => 67
  | 4 => 33
  | 5 => 96
  | 6 => 33
  | 7 => 28
  | 8 => 42
  | 9 => 28
  | 10 => 28
  | 11 => 49
  | 12 => 56
  | 13 => 67
  | 14 => 100
  | 15 => 113
  | 16 => 28
  | 17 => 96
  | 18 => 43
  | _ => 43

theorem mirror_all : ∀ i, Crest.Moves s.Z ε (fee i) (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact ((h3_03 s).flip)
  · exact ((h5_01 s).flip)
  · exact ((h6_12 s))
  · exact ((h7_02 s).flip)
  · exact ((h8_12 s).flip)
  · exact ((h26_13 s).flip)
  · exact ((h9_13 s))
  · exact ((h10_02 s))
  · exact ((h11_03 s).flip)
  · exact ((h12_03 s))
  · exact ((h13_03 s))
  · exact ((h14_13 s).flip)
  · exact ((h21_02 s).flip)
  · exact ((h15_02 s))
  · exact ((h45_23 s))
  · exact ((h16_12 s).flip)
  · exact ((h17_02 s).flip)
  · exact ((h19_03 s).flip)
  · exact ((h32_23 s))
  · exact ((h40_13 s))

theorem blank {x : Fin 50} {i j : I} {a : ℕ} (e : Lane.Clear s a x i j) :
    Attempt.Match s.Z ε a 1 (s.ray x i j false) := by
  exact ⟨1,0,a*ε,Step.one _,e,by rw [zero_add]⟩

theorem walk27 : Crest.Bound s.Z ε 632
    ((letters s 15) * (letters s 9)⁻¹ * (letters s 15) * (letters s 9)⁻¹) (-1) := by
  have e := Attempt.ticket4 (t:=632) s.pos
    ((h49_03 s).ticket (r10_03 s))
    ((h49_23 s).flip.ticket (r8_23 s).reverse)
    ((h49_12 s).flip.ticket (r10_12 s))
    ((h49_01 s).flip.ticket (r8_01 s).reverse)
    (by decide)
  exact e

#print axioms mirror_all

end
end MIPStar.Connes.Phase3Gap.LaneSaber
