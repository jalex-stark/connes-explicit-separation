import Connes.GapFormal.FolioOrbit

/-! costfree.tex. Measuring a computational word and a stable translation character. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)

variable {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    (f : V → Q) (L : Q → V →ₗ[F] V)

variable (h : Stable f L)

omit [Fintype Q] in
/-- A commuting product of readout and spectral projectors is idempotent (sec:freegame). -/
lemma cut_sq (q : Q) (u : V) (a : Stable f L) :
    let R := band f q * (spectrum p L q).E u
    R * R = R := by
  dsimp only
  rw [Matrix.mul_assoc,← Matrix.mul_assoc ((spectrum p L q).E u),
    ← (preserve_e p f L a q u).eq,Matrix.mul_assoc,(spectrum p L q).proj,
    ← Matrix.mul_assoc,band_sq]

/-- The question controls the translation subspace (sec:freegame). -/
def controlled (h : Stable f L) : Projectors (Q × V) (V × V) where
  E a := band f a.1 * (spectrum p L a.1).E a.2
  pos a := by
    have g := (posSemidef_conjTranspose_mul_self
      (band f a.1 * (spectrum p L a.1).E a.2)).nonneg
    rw [conjTranspose_mul,proj_star,band_star,← (preserve_e p f L h a.1 a.2).eq,
      cut_sq p f L _ _ h] at g
    exact g
  sum := by simp only [Fintype.sum_prod_type,← Matrix.mul_sum,Projectors.sum,
    Matrix.mul_one,band_sum]
  proj a := cut_sq p f L a.1 a.2 h

/-- A controlled outcome is supported on its stated computational value (sec:freegame). -/
lemma selected (a : Q × V) :
    band f a.1 * (controlled p f L h).E a = (controlled p f L h).E a := by
  simp only [controlled,← Matrix.mul_assoc,band_sq]

/-- A controlled outcome has the selected translation character (sec:freegame). -/
lemma sign_x (a : Q × V) (k : V) :
    x p (L a.1 k) * (controlled p f L h).E a =
    sgn (p.twist.bit k a.2) • (controlled p f L h).E a := by
  have e : x p (L a.1 k) * (spectrum p L a.1).E a.2 =
      sgn (p.twist.bit k a.2) • (spectrum p L a.1).E a.2 :=
    (groupX p (L a.1)).eigen p.twist k a.2
  simp only [controlled]
  rw [← Matrix.mul_assoc,← (preserve p f L h a.1 k).eq,Matrix.mul_assoc,e,Matrix.mul_smul]

#print axioms controlled
#print axioms selected
#print axioms sign_x
end MIPStar.GapFormal.ScalePrice.Bell
