import Deprecated.Connes.Phase3Gap.Minor
import Deprecated.Connes.Phase3Gap.ThinFlags
import Deprecated.Connes.Phase3Gap.ThinVector
import Deprecated.Connes.Phase3Gap.Seven
import Deprecated.Connes.Phase3Gap.SharpWalk
import Deprecated.Connes.Phase3Gap.Six

/-! Separate three costs in the 41-word conversion. Directly read the
cyclic identities, pay the smaller chord price for the shear calculations,
and keep the full transfer estimate for the remaining single relations. -/
namespace MIPStar.Connes.Phase3Gap.Dual
open Square Crown Crest
noncomputable section
variable {d k r : ℕ} {η : ℝ} {Z : Rect d k}
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

theorem convert_seed {X : Fin 48 → U d} {Y : Fin 48 → U k} {a : ℕ}
    (h : ∀ i, Step (((7:ℕ):ℝ)*η) Z Z (X i) (Y i)) (p : 0 ≤ η) (ha : 384 ≤ a)
    (g : Arch.Seed (Crest.Bound Z (a*η) 48) X (-1))
    (c : Chord.Pair (Bound Z η 1344) X (-1))
    (u : Cyclic.TestCore (Cyclic.State Z) (Minor.low η) (Cyclic.Lift X))
    (z : 31/64 ≤ size Z) (q : 150*(a*η) ≤ tiny r) : Witness (tiny r) := by
  let θ := Minor.low η
  let γ : ℝ := 7/4*(2*(a*η))
  have ep := Triple.scheme (show 0 ≤ 2*(a*η) by positivity)
    (Arch.lifted (by positivity) g)
  have f (i : Fin 24) : Step θ (Cyclic.State Z) (Cyclic.State Z)
      (Cyclic.Lift X i) (Cyclic.Lift Y i) :=
    (Narrow.match_lift (Arch.match_lift h (by positivity)) (by positivity) i).mono
      (by unfold θ Minor.low; push_cast; linarith)
  have t := fun i => Crest.moves (f i)
  have w : 0 ≤ θ := by unfold θ Minor.low; positivity
  have v : 0 ≤ γ := by unfold γ; positivity
  have le : 596*θ ≤ 50*γ := by
    have b := mul_le_mul_of_nonneg_right (show (384:ℝ) ≤ a by exact_mod_cast ha) p
    unfold θ Minor.low γ
    linarith only [p,b]
  apply Six.normalize (u:=Crest.expand (Cyclic.Lift X))
    (v:=Crest.expand (Cyclic.Lift Y))
    (η:=((50:ℕ):ℝ)*γ) (Six.lower z)
  · intro i
    exact (Crest.mirrors t w i).mono (by push_cast; linarith only [w,le])
  · exact SharpWalk.walk t ep v u (Minor.apply_lifts p c) w le
  · push_cast
    unfold γ
    linarith only [q]

variable {X : Fin 20 → U d} {Y : Fin 20 → U k}
    (m : ∀ i, Step η Z Z (X i) (Y i)) (h : 0 ≤ η)
include m h

theorem braid (g : Braid.Rows (Bound Z η 16) X (-1))
    (z : 31/64 ≤ size Z) (q : 150*(400*η) ≤ tiny r) :
    Witness (tiny r) := by
  obtain ⟨b,c⟩ := ThinFlags.transfer_vector m h g
  rw [show Bound Z η 19200 = Bound Z (((400:ℕ):ℝ)*η) 48 by
    unfold Bound
    push_cast
    rw [show (19200:ℝ)*η = 48*(400*η) by ring]] at b
  exact convert_seed (Seven.braid m h) h (by decide) b c (Minor.braid m h g) z
    (by push_cast; exact q)

theorem saber (g : BlockBias.Saber.Full (Bound Z η 1) X (-1))
    (z : 31/64 ≤ size Z) (q : 150*(384*η) ≤ tiny r) :
    Witness (tiny r) := by
  obtain ⟨b,c⟩ := ThinVector.transfer_vector m h g
  rw [show Bound Z η 18432 = Bound Z (((384:ℕ):ℝ)*η) 48 by
    unfold Bound
    push_cast
    rw [show (18432:ℝ)*η = 48*(384*η) by ring]] at b
  exact convert_seed (Seven.saber m h) h (by decide) b c (Minor.saber m h g) z
    (by push_cast; exact q)

#print axioms convert_seed
#print axioms braid
#print axioms saber
end
end MIPStar.Connes.Phase3Gap.Dual
