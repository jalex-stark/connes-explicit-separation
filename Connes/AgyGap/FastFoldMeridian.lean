import Connes.Phase3Gap.Malt
import Connes.AgyGap.MeridianProfiles

/-! Fold65 exclusion using FastFold.claims and Meridian.raw. -/
namespace MIPStar.Connes.AgyGap.FastFoldMeridian
open Phase3Gap Phase3Gap.FastFold Square Crest Crown ConnesSeven Point Phase3Obstruction
noncomputable section
set_option maxHeartbeats 7200000
set_option maxRecDepth 65536
variable {d k : ℕ} {Z : Rect d k} {η : ℝ} {X : Fin 27 → U d} {Y : Fin 27 → U k}

theorem season (n : 0 < size Z) (q : η ≤ size Z*(tiny 123/(2271/1000)))
    (m : ∀ i, Moves Z η (fee i) (X i) (Y i))
    (b : Chisel.Claims fees (first X) (Bound Z η)) : False := by
  have p := tiny_pos 123
  refine Chisel.receive (J:=161) (K:=109) (W:=44109)
    (x:=4118/100) (z:=4118/100) (δ:=tiny 123/(2271/1000))
    (a:=29) (r:=29) (t:=29) (y:=29) (C:=first Y)
    n q (by positivity) b (m 0) (m 1) (m 2) (m 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro _ D raw sh mo fi ba hd ha
  exact Phase3Obstruction.Meridian.raw raw sh mo fi ba hd ha AgyGap.Meridian.folded

theorem growing (s : Attempt Fold65.table Z η) (ht : size Z = 1)
    (q : (455/100)*η ≤ tiny 123) : False := by
  have v : 1/2 ≤ size s.Z+32*η := s.frame.concentrated ht
  have x : 4999/10000 ≤ size s.Z := by
    have e : tiny 123 ≤ 1/1000000000 := by norm_num [tiny]
    linarith only [v,q,e]
  have e := mul_le_mul_of_nonneg_right x (tiny_pos 123).le
  have g := mirror_all s
  exact season (by linarith only [x]) (by linarith only [e,q,s.pos]) g
    (claims s.pos g (gather g (cycles s)))

#print axioms season
#print axioms growing
end
end MIPStar.Connes.AgyGap.FastFoldMeridian
