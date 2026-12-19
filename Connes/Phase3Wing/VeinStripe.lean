import Connes.Phase3Wing.TrussStripe
import Connes.Phase3Wing.VeinPalette
import Connes.Phase3Wing.VeinStarts
import Connes.Phase3Wing.Compression

/-! The first group of missing comparisons includes two opposite
orientations of the same control. Both arms use the short estimate. -/
namespace MIPStar.Connes.Phase3Wing.Vein
open Foil Square Matrix AltPort Trit Clip Cross Prism BlockWing.Span
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private theorem tests :
    planned scheme find 0 [(1,3),(1,5),(1,37),(2,3),(30,1)] = true := by decide

theorem first : Charges scheme find 0 := by
  intro d k T Q δ X _ g h v _
  have base := starts_bounds g h
  have short3 : Slide T (1220000*δ) (g.u (1,0)) (g.u (3,0)) true :=
    base (1,3) (by decide)
  have short10 : Slide T (1220000*δ) (g.u (1,0)) (g.u (10,0)) true :=
    base (1,10) (by decide)
  have ve := Balance.vanish (m:=0) v 49 76 23 (30,0) (10,0) (1,1)
    rfl rfl rfl (by decide) (Twine.switch (anti_flip 1 0 short10))
  have vo := Balance.vanish (m:=0) v 29 77 15 (30,1) (3,1) (1,1)
    rfl rfl rfl (by decide) (Twine.switch (anti_flip 1 1 short3))
  change BlockWing.Vanishes T _ (g.u (30,1)) (g.u (1,1)) at vo
  rw [show g.u (30,1) = -(g.u (30,0)) from g.flipped (30,0)] at vo
  change BlockWing.Vanishes T _ (g.u (30,0)) (g.u (1,1)) at ve
  have swap := BlockWing.pair ve vo
  rw [show g.u (1,1) = -(g.u (1,0)) from g.flipped (1,0)] at swap
  have z := slide_bits true false swap
  rw [show twist true (-(g.u (1,0))) = g.u (1,0) by simp [twist]] at z
  have paid (u) (a : u ∈ starts) :
      Slide T (15900000*δ) (g.u (u.1,0)) (g.u (u.2,0)) true := by
    apply (base u a).mono
    apply (mul_le_mul_of_nonneg_right (Truss.upper_le u) g.nonneg).trans
    linarith only [g.nonneg]
  refine Vein.confirm (g:=g) tests ?_
  intro b u
  simp only [List.mem_cons,List.not_mem_nil,or_false] at u
  rcases u with rfl|rfl|rfl|rfl|rfl
  · exact paid (1,3) (by decide)
  · exact paid (1,5) (by decide)
  · exact paid (1,37) (by decide)
  · exact paid (2,3) (by decide)
  · exact (Twine.switch z).mono (by linarith only [g.nonneg])

#print axioms first
end MIPStar.Connes.Phase3Wing.Vein
