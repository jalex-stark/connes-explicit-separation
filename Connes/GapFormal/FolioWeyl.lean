import Connes.GapFormal.FolioPair

/-! costfree.tex. Weyl operators for two seed registers. -/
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

/-- Z(b)X(q), on the pair of m-bit registers (sec:freegame). -/
def weyl (b q : (V × V)) : Op (V × V) :=
  Matrix.of fun i j => if i+q = j then (sgn ((pairing p).bit b i) : ℂ) else 0

omit [Fintype V] in
/-- The zero Weyl parameters give the identity (sec:freegame). -/
lemma weyl_zero : weyl p 0 0 = 1 := by
  ext i j
  simp [weyl, one_apply, (pairing p).zero_left, sgn]

/-- The exact sign introduced when moving the second phase through the first translation
(sec:freegame). -/
theorem weyl_mul (b q r s : (V × V)) :
    weyl p b q * weyl p r s = sgn ((pairing p).bit r q) • weyl p (b+r) (q+s) := by
  ext i j
  simp only [weyl,Matrix.mul_apply,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ, if_true, Matrix.smul_apply, Complex.real_smul, add_assoc,
    (pairing p).right r i q, (pairing p).left i b r,sgn_xor,Complex.ofReal_mul]
  split_ifs <;> ring

omit [Fintype V] in
/-- When the two masks are orthogonal the signed translation is self-adjoint (sec:freegame). -/
lemma weyl_star (b q : (V × V)) (h : (pairing p).bit b q = false) :
    (weyl p b q)ᴴ = weyl p b q := by
  ext i j
  have he : j+q = i ↔ i+q = j := by
    constructor <;> intro e <;> rw [← e,add_assoc,(pairing p).two (pairing_inj p) q,add_zero]
  simp only [weyl,conjTranspose_apply,of_apply,he]
  split_ifs with e
  · rw [← e,(pairing p).right,h,Bool.xor_false,Complex.star_def,Complex.conj_ofReal]
  · exact star_zero _

/-- Compute the commutation sign of two Weyl operators (sec:freegame). -/
lemma weyl_comm (b q r s : (V × V)) (h : (pairing p).bit r q = (pairing p).bit b s) :
    weyl p b q * weyl p r s = weyl p r s * weyl p b q := by
  rw [weyl_mul,weyl_mul,h,add_comm b,add_comm q]

/-- A linear family of signed translations without any internal sign (sec:freegame). -/
def translations (b q : V →+ (V × V))
    (h : ∀ u v, (pairing p).bit (b u) (q v) = false) : Action V (V × V) where
  M u := weyl p (b u) (q u)
  zero := by rw [map_zero,map_zero,weyl_zero]
  add u v := by rw [weyl_mul,h,show sgn false = 1 from rfl,one_smul,map_add,map_add]
  star u := weyl_star p _ _ (h u u)

/-- Any two such lists with equal cross signs form a valid prompt (sec:freegame). -/
def prompt (b q r s : V →+ (V × V))
    (h₁ : ∀ u v, (pairing p).bit (b u) (q v) = false)
    (h₂ : ∀ u v, (pairing p).bit (r u) (s v) = false)
    (h₃ : ∀ u v, (pairing p).bit (r v) (q u) = (pairing p).bit (b u) (s v)) :
    Prompt p (V × V) :=
  ⟨translations p b q h₁,translations p r s h₂,fun u v => weyl_comm p _ _ _ _ (h₃ u v)⟩

#print axioms weyl_mul
#print axioms weyl_star
#print axioms prompt

end MIPStar.GapFormal.ScalePrice.Bell
