import Connes.Phase3Gap.Gust

namespace MIPStar.Connes.Phase3Gap.Gust
open Branch Reef Square Weft
noncomputable section
variable {n m l t : ℕ} {s : Layout n l t} {c : Board n m}
  {col : Bay.Code (m+t) l} {code : Bay.Code l (m+t)} {z : Fin t → Fin m × J}
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

open Crown in
theorem forces {C : ℝ} {b : ℕ} (g : s.Valid c) (cert : ready s c z)
    (check : safe s c code col z) (good : Bay.valid (mute (play s c) col) code)
    (gap : ∀ x y, hidden col x y = true → code x = none)
    {marks : Fin (m+t) → Bool} (sync : Gust.same marks col)
    (right : Bay.valid (Skiff.dual (retag (Bay.play (play s c) code) marks)) col)
    (read : Point.Reading c C) (hc : 111*C ≤ 32*2^b) :
    Point.Forces (Skiff.game (Bay.play (play s c) code) col) b := by
  intro d k r T ε u ht he
  have pair := Gust.repair sync right u ht
  rw [exchange] at pair
  obtain ⟨D,K,Y,w,v,t⟩ := pair
  obtain ⟨_,_,_,j,⟨q⟩⟩ := recover g cert check good v gap t w
  apply read q j
  have a := mul_le_mul_of_nonneg_right hc u.pos
  refine le_trans (b:=2^b*ε) (by linarith only [a]) ?_
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (tiny_mul (by omega))

#print axioms forces
end
end MIPStar.Connes.Phase3Gap.Gust
