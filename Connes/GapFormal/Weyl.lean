import Connes.GapFormal.Registers

/-! Dinur/paper/squaremeasure.tex. Real signed permutation matrices on two
registers. The phase mask is applied on the left of the translation. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix Finset
set_option maxHeartbeats 1000000

variable {m : ℕ}

/-- Z(p)X(q), on the pair of m-bit registers (sec:square). -/
def weyl (p q : Pair m) : Op (Pair m) :=
  Matrix.of fun i j => if i+q = j then (sgn ((pairing m).bit p i) : ℂ) else 0

/-- The zero translation and zero phase give the identity (sec:square). -/
lemma weyl_zero : weyl (m:=m) 0 0 = 1 := by
  ext i j
  simp [weyl, one_apply, (pairing m).zero_left, sgn]

/-- The exact sign introduced when moving the second phase through the first translation
(sec:square). -/
theorem weyl_mul (p q r s : Pair m) :
    weyl p q * weyl r s = sgn ((pairing m).bit r q) • weyl (p+r) (q+s) := by
  ext i j
  simp only [weyl,Matrix.mul_apply,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ, if_true, Matrix.smul_apply, Complex.real_smul, add_assoc,
    (pairing m).right r i q, (pairing m).left i p r,sgn_xor,Complex.ofReal_mul]
  split_ifs <;> ring

/-- When the two masks are orthogonal the signed translation is self-adjoint (sec:square). -/
lemma weyl_star (p q : Pair m) (h : (pairing m).bit p q = false) :
    (weyl p q)ᴴ = weyl p q := by
  ext i j
  have he : j+q = i ↔ i+q = j := by
    constructor <;> intro e <;> rw [← e,add_assoc,(pairing m).two (pairing_inj _) q,add_zero]
  simp only [weyl,conjTranspose_apply,of_apply,he]
  split_ifs with e
  · rw [← e,(pairing m).right,h,Bool.xor_false,Complex.star_def,Complex.conj_ofReal]
  · exact star_zero _

/-- Weyl operators commute when the two cross pairings agree (sec:square). -/
lemma weyl_comm (p q r s : Pair m) (h : (pairing m).bit r q = (pairing m).bit p s) :
    weyl p q * weyl r s = weyl r s * weyl p q := by
  rw [weyl_mul,weyl_mul,h,add_comm p,add_comm q]

/-- A linear family of signed translations without any internal sign (sec:square). -/
def translations (p q : Bits m →+ Pair m)
    (h : ∀ u v, (pairing m).bit (p u) (q v) = false) : Action (Bits m) (Pair m) where
  M u := weyl (p u) (q u)
  zero := by rw [map_zero,map_zero,weyl_zero]
  add u v := by rw [weyl_mul,h,show sgn false = 1 from rfl,one_smul,map_add,map_add]
  star u := weyl_star _ _ (h u u)

/-- Any two such lists with equal cross signs form a valid prompt (sec:square). -/
def prompt (p q r s : Bits m →+ Pair m)
    (h₁ : ∀ u v, (pairing m).bit (p u) (q v) = false)
    (h₂ : ∀ u v, (pairing m).bit (r u) (s v) = false)
    (h₃ : ∀ u v, (pairing m).bit (r v) (q u) = (pairing m).bit (p u) (s v)) :
    Prompt m (Pair m) :=
  ⟨translations p q h₁,translations r s h₂,fun u v => weyl_comm _ _ _ _ (h₃ u v)⟩

#print axioms weyl_mul
#print axioms weyl_star
#print axioms prompt
end MIPStar.GapFormal.Square
