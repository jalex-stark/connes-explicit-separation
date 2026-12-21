import Deprecated.Connes.Phase3Wing.PlumPrimer
import Connes.Phase3Wing.VeinEvidence
import Deprecated.Connes.Phase3Wing.NacreBridge

/-! At gate 22 keep the positive activation of sign 37. At gate 45
keep the negative activation of the same sign. Their common selector
can be recovered without its own side question. -/
namespace MIPStar.Connes.Phase3Wing.Plum
open Nacre
open Matrix AltPort Square Trit Clip Prism Cross
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 5000000
variable {d k : ℕ} {T : Rect d k} {δ : ℝ} {Q : Clip.Bits 60 k} {X : Fin 98 → Obs d}

theorem control {A B : Obs d} (g : Registers T Q δ)
    (law : Row g (0,0) (1,0) (2,0))
    (cap : Foil.LayerCap T δ (g.u (37,0)) (g.u (1,0)))
    (x18 : Slide T (260000*δ) (g.u (1,0)) (g.u (18,0)) true)
    (x51 : Slide T (1000000*δ) (g.u (2,0)) (g.u (51,0)) true)
    (h0 : Slide T (2048*δ) (g.u (18,1)) (g.u (37,0)) false)
    (h1 : Slide T (2048*δ) (g.u (51,0)) (g.u (1,0)) false)
    (h2 : Slide T (2048*δ) (g.u (18,0)) (g.u (2,0)) false)
    (h3 : Slide T (2048*δ) (g.u (18,0)) (g.u (37,0)) false)
    {Z : M k} (hz : IsStarProjection Z)
    (ea : Meet T A (Clip.read Q (37,1)) Z (12/5*δ))
    (ed : Meet T B (Clip.read Q (1,1)) Z (12/5*δ))
    (eb' : Meet T A (Clip.read Q (37,1)) (Clip.read Q (18,1)) (12/5*δ))
    (et' : Meet T B (Clip.read Q (1,1)) (Clip.read Q (51,0)) (12/5*δ)) :
    Slide T (1250000*δ) (g.u (1,0)) (g.u (37,0)) true ∧
    Near T (Clip.read Q (0,0)) (Clip.read Q (37,0)) (30000*(12/5*δ)) := by
  have eb := Lace.observed (g:=g) (p:=(37,1)) (q:=(18,1)) hz ea eb'
  have et := Lace.observed (g:=g) (p:=(1,1)) (q:=(51,0)) hz ed et'
  have y := eb
  have o := et
  rw [show g.u (37,1) = -(g.u (37,0)) from g.flipped (37,0),L_neg,← sub_eq_add_neg] at y
  rw [show g.u (1,1) = -(g.u (1,0)) from g.flipped (1,0),L_neg,← sub_eq_add_neg] at o
  have x37 := Nacre.branch (g.involution (1,0)) (g.involution (37,0)) cap
    (g.mirrored _) (g.mirrored (18,1)) (g.mirrored _)
    h0 h1
    (Twine.switch (anti_flip 0 1 x18)) y o g.nonneg
  refine ⟨x37,?_⟩
  have ra := (right_anti (1,1) (37,1) x37).mono
    (show 480*δ+1250000*δ/2 ≤ 626000*δ by linarith only [g.nonneg])
  have coupled' := Nacre.coupled (Clip.proj _ (1,1)) (Clip.proj _ (37,1)) hz ed ea ra g.nonneg
  have followed := Nacre.follow (g.mirrored (1,1)) (g.mirrored (37,1)) (anti_flip 1 1 x37)
    (anti_flip 1 1 x18) coupled' eb et g.nonneg
  rw [show g.u (37,1) = -(g.u (37,0)) from g.flipped (37,0),
      show g.u (18,1) = -(g.u (18,0)) from g.flipped (18,0),neg_prod,prod_neg,neg_neg] at followed
  have sa : Slide T (16384*δ) (g.u (2,0)) (g.u (1,1)) false := by
    let j := Row.law ![0,1,2] law
    have kt : AtVec T (8192*δ+8192*δ) (g.u (2,0)*g.u (1,0)) (g.u (1,0)*g.u (2,0)) :=
      (j 2 1 0 (by decide)).trans (j 1 2 0 (by decide)).symm
    rw [show g.u (1,1) = -(g.u (1,0)) from g.flipped (1,0),Slide,twist,if_neg (by decide),prod_neg,neg_prod]
    exact kt.neg.mono (by linarith only)
  have w := Nacre.exchange (g.mirrored (1,1)) (g.mirrored (2,0)) (g.mirrored (18,0))
    (g.mirrored (37,0)) sa x51
    (Twine.switch (anti_flip 1 0 x18)) h2
    h3 followed g.nonneg
  have b := Nacre.bridge (g.mirrored (2,0)) (g.mirrored (37,0))
    (Row.law ![0,1,2] law 1 2 0 (by decide)) x37 w g.nonneg
  have observed := mirror_pair (i:=(0,0)) (j:=(37,0)) (g:=g) b
  exact observed

end
end MIPStar.Connes.Phase3Wing.Plum
