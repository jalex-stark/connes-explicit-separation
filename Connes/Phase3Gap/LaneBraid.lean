import Connes.Phase3Gap.LaneBraidLinks
import Connes.Braid.Vector

/-! Same Braid.Frame table, orientations and signed identities. Each link
uses its actual cost in the focused comparison on whole signs. -/
namespace MIPStar.Connes.Phase3Gap.LaneBraid
open LaneBraid
open Square Win Braid.Frame
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
variable {d k : ℕ} {ε : ℝ} {T : Rect d k} (s : Attempt table T ε)

variable {G : Type} [Group G]

def fee : Fin 20 → ℕ
  | 0 => 28
  | 1 => 33
  | 2 => 28
  | 3 => 67
  | 4 => 28
  | 5 => 28
  | 6 => 33
  | 7 => 54
  | 8 => 34
  | 9 => 108
  | 10 => 28
  | 11 => 28
  | 12 => 67
  | 13 => 67
  | 14 => 96
  | 15 => 33
  | 16 => 28
  | 17 => 96
  | 18 => 43
  | _ => 38

theorem mirror_all : ∀ i, Crest.Moves s.Z ε (fee i) (letters s i) (partners s i) := by
  intro i
  fin_cases i
  · exact ((h3_01 s).flip)
  · exact ((h5_12 s).flip)
  · exact ((h7_01 s))
  · exact ((h8_13 s).flip)
  · exact ((h9_02 s).flip)
  · exact ((h10_02 s).flip)
  · exact ((h11_13 s).flip)
  · exact ((h12_12 s))
  · exact ((h13_03 s))
  · exact ((h14_01 s).flip)
  · exact ((h15_01 s).flip)
  · exact ((h16_02 s).flip)
  · exact ((h37_13 s).flip)
  · exact ((h17_13 s).flip)
  · exact ((h46_02 s))
  · exact ((h18_23 s).flip)
  · exact ((h19_02 s).flip)
  · exact ((h21_01 s).flip)
  · exact ((h33_13 s))
  · exact ((h41_02 s))

theorem blank {x : Fin 51} {i j : I} {a : ℕ} (e : Lane.Clear s a x i j) :
    Attempt.Match s.Z ε a 1 (s.ray x i j false) := by
  exact ⟨1,0,a*ε,Step.one _,e,by rw [zero_add]⟩

theorem walk28 : Crest.Bound s.Z ε 668
    ((letters s 15) * (letters s 9)⁻¹ * (letters s 15) * (letters s 9)⁻¹) (-1) := by
  have e := Attempt.ticket4 (t:=668) s.pos
    ((h50_12 s).ticket (r20_12 s))
    ((h50_23 s).ticket (r6_23 s).reverse)
    ((h50_03 s).flip.ticket (r20_03 s))
    ((h50_01 s).ticket (r6_01 s).reverse)
    (by decide)
  exact e

#print axioms mirror_all

end
end MIPStar.Connes.Phase3Gap.LaneBraid
