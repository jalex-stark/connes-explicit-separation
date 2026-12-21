import Connes.Dinur.BridgePath.Walsh
import Connes.Dinur.BridgePath.Plane
import Connes.GapFormal.TerminalScore

/-! Dinur/paper/squaremeasure.tex. Joint spectral measurements for a binary
representation via its finite character projectors (sec:square). -/
noncomputable section
namespace MIPStar.GapFormal.Square

section
open MIPStar.Connes.Dinur Bridge BridgePath Matrix Finset
open scoped MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

/-- A self-adjoint matrix representation of a binary mask space. -/
structure Action (U ι : Type) [AddCommGroup U] [Fintype ι] [DecidableEq ι] where
  M : U → Op ι
  zero : M 0 = 1
  add : ∀ u v, M (u+v) = M u * M v
  star : ∀ u, (M u)ᴴ = M u

namespace Action
variable {U ι : Type} [AddCommGroup U] [Fintype ι] [DecidableEq ι] [Fintype U]
    (T : Action U ι) (H : Twist U)

/-- Fourier projector onto the reported character a. -/
def E (a : U) : Op ι := ∑ u, (unif u * sgn (H.bit u a)) • T.M u

/-- Each real character sign squares to one. -/
lemma sign_sq (p : Bool) : sgn p * sgn p = 1 := by cases p <;> simp [sgn]

/-- Each Fourier projection is self-adjoint. -/
lemma self (a : U) : (T.E H a)ᴴ = T.E H a := by
  simp only [E,conjTranspose_sum,conjTranspose_smul,star_trivial,T.star]

/-- Each parity is sharp on the observed fine outcome. -/
theorem eigen (v a : U) : T.M v * T.E H a = sgn (H.bit v a) • T.E H a := by
  simp only [E,Matrix.mul_sum,Matrix.mul_smul,← T.add,Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft v)]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addLeft,unif,smul_smul,H.left a v u,sgn_xor]
  congr 1
  rw [mul_left_comm, ← mul_assoc (sgn _),sign_sq,one_mul]

/-- Character orthogonality makes each spectral effect idempotent. -/
lemma idempotent (a : U) : T.E H a * T.E H a = T.E H a := by
  calc
    _ = ∑ u, unif u • T.E H a := by
      conv_lhs => lhs; unfold E
      rw [Matrix.sum_mul]
      refine sum_congr rfl fun u _ => ?_
      rw [Matrix.smul_mul,T.eigen,smul_smul,mul_assoc,sign_sq,mul_one]
    _ = _ := by rw [← Finset.sum_smul,unif_total,one_smul]

/-- Summing the spectral projections gives the identity. -/
lemma total (hinj : Function.Injective H.bit) : ∑ a, T.E H a = 1 := by
  classical
  have orth (u : U) : (∑ a, unif u * sgn (H.bit u a)) = if u = 0 then 1 else 0 := by
    simpa only [unif, H.zero_left,show sgn false = 1 from rfl,mul_one] using
      walsh_rows H hinj u 0
  unfold E
  rw [sum_comm]
  simp only [← Finset.sum_smul,orth,ite_smul,one_smul,zero_smul,sum_ite_eq',mem_univ,
    if_true,T.zero]

/-- The finite PVM used on each prompt. -/
def measure (hinj : Function.Injective H.bit) : Projectors U ι where
  E := T.E H
  pos a := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (T.E H a)).nonneg
    rwa [T.self,T.idempotent] at h
  sum := T.total H hinj
  proj := T.idempotent H

end Action

end

/-! Dinur/paper/squaremeasure.tex. Pair the two register masks and
measure two commuting binary representations in a common basis (sec:square). -/
section
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix
open scoped MatrixOrder
set_option maxHeartbeats 1200000

/-- The direct-sum binary pairing. -/
def pairing (m : ℕ) : Twist (Pair m) where
  bit x y := (dot m).bit x.1 y.1 ^^ (dot m).bit x.2 y.2
  left w := ((show Parity fun x : Pair m => (dot m).bit x.1 w.1 from
    fun x y => (dot m).left w.1 x.1 y.1).xor (show Parity fun x : Pair m =>
      (dot m).bit x.2 w.2 from fun x y => (dot m).left w.2 x.2 y.2))
  right u := ((show Parity fun y : Pair m => (dot m).bit u.1 y.1 from
    fun x y => (dot m).right u.1 x.1 y.1).xor (show Parity fun y : Pair m =>
      (dot m).bit u.2 y.2 from fun x y => (dot m).right u.2 x.2 y.2))

/-- The two-register bit pairing separates masks. -/
theorem pairing_inj (m : ℕ) : Function.Injective (pairing m).bit := by
  intro u v h
  apply Prod.ext
  · apply dot_inj m
    funext z
    simpa [pairing,(dot m).zero_right] using congrFun h (z,0)
  · apply dot_inj m
    funext z
    simpa [pairing,(dot m).zero_right] using congrFun h (0,z)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- Two commuting lists define one prompt. -/
structure Prompt (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : Action (Bits m) ι
  b : Action (Bits m) ι
  comm : ∀ u w, a.M u * b.M w = b.M w * a.M u

namespace Prompt
variable (P : Prompt m ι)

/-- The action on all pairs of masks. -/
def joint : Action (Pair m) ι where
  M v := P.a.M v.1 * P.b.M v.2
  zero := by rw [Prod.fst_zero,Prod.snd_zero,P.a.zero,P.b.zero,Matrix.one_mul]
  add u v := by
    rw [Prod.fst_add,Prod.snd_add,P.a.add,P.b.add,Matrix.mul_assoc,
      ← Matrix.mul_assoc (P.a.M v.1),P.comm, Matrix.mul_assoc,Matrix.mul_assoc]
  star v := by rw [conjTranspose_mul,P.a.star,P.b.star,P.comm]

/-- Both outcomes of the prompt. -/
def measure : Projectors (Pair m) ι := P.joint.measure (pairing m) (pairing_inj m)

/-- The first spectral value. -/
theorem fst (u : Bits m) (a : Pair m) :
    P.a.M u * P.measure.E a = sgn ((dot m).bit u a.1) • P.measure.E a := by
  have h := P.joint.eigen (pairing m) (u,0) a
  change (P.a.M u * P.b.M 0) * P.measure.E a =
    sgn ((dot m).bit u a.1 ^^ (dot m).bit 0 a.2) • P.measure.E a at h
  simpa [P.b.zero,(dot m).zero_left] using h

/-- The second spectral value. -/
theorem snd (u : Bits m) (a : Pair m) :
    P.b.M u * P.measure.E a = sgn ((dot m).bit u a.2) • P.measure.E a := by
  have h := P.joint.eigen (pairing m) (0,u) a
  change (P.a.M 0 * P.b.M u) * P.measure.E a =
    sgn ((dot m).bit 0 a.1 ^^ (dot m).bit u a.2) • P.measure.E a at h
  simpa [P.a.zero,(dot m).zero_left] using h

/-- Parity of two entries, with arbitrary masks. -/
theorem both (u w : Bits m) (a : Pair m) :
    P.a.M u * P.b.M w * P.measure.E a =
      sgn ((dot m).bit u a.1 ^^ (dot m).bit w a.2) • P.measure.E a :=
  P.joint.eigen (pairing m) (u,w) a

end Prompt

end

/-! Dinur/paper/squaremeasure.tex. Real signed permutation matrices on two
registers. The phase mask is applied on the left of the translation (sec:square). -/
section
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix Finset
set_option maxHeartbeats 1000000

variable {m : ℕ}

/-- Z(p)X(q), on the pair of m-bit registers. -/
def weyl (p q : Pair m) : Op (Pair m) :=
  Matrix.of fun i j => if i+q = j then (sgn ((pairing m).bit p i) : ℂ) else 0

/-- The zero translation and zero phase give the identity. -/
lemma weyl_zero : weyl (m:=m) 0 0 = 1 := by
  ext i j
  simp [weyl, one_apply, (pairing m).zero_left, sgn]

/-- The exact sign introduced when moving the second phase through the first translation. -/
theorem weyl_mul (p q r s : Pair m) :
    weyl p q * weyl r s = sgn ((pairing m).bit r q) • weyl (p+r) (q+s) := by
  ext i j
  simp only [weyl,Matrix.mul_apply,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ, if_true, Matrix.smul_apply, Complex.real_smul, add_assoc,
    (pairing m).right r i q, (pairing m).left i p r,sgn_xor,Complex.ofReal_mul]
  split_ifs <;> ring

/-- When the two masks are orthogonal the signed translation is self-adjoint. -/
lemma weyl_star (p q : Pair m) (h : (pairing m).bit p q = false) :
    (weyl p q)ᴴ = weyl p q := by
  ext i j
  have he : j+q = i ↔ i+q = j := by
    constructor <;> intro e <;> rw [← e,add_assoc,(pairing m).two (pairing_inj _) q,add_zero]
  simp only [weyl,conjTranspose_apply,of_apply,he]
  split_ifs with e
  · rw [← e,(pairing m).right,h,Bool.xor_false,Complex.star_def,Complex.conj_ofReal]
  · exact star_zero _

/-- Weyl operators commute when the two cross pairings agree. -/
lemma weyl_comm (p q r s : Pair m) (h : (pairing m).bit r q = (pairing m).bit p s) :
    weyl p q * weyl r s = weyl r s * weyl p q := by
  rw [weyl_mul,weyl_mul,h,add_comm p,add_comm q]

/-- A linear family of signed translations without any internal sign. -/
def translations (p q : Bits m →+ Pair m)
    (h : ∀ u v, (pairing m).bit (p u) (q v) = false) : Action (Bits m) (Pair m) where
  M u := weyl (p u) (q u)
  zero := by rw [map_zero,map_zero,weyl_zero]
  add u v := by rw [weyl_mul,h,show sgn false = 1 from rfl,one_smul,map_add,map_add]
  star u := weyl_star _ _ (h u u)

/-- Any two such lists with equal cross signs form a valid prompt. -/
def prompt (p q r s : Bits m →+ Pair m)
    (h₁ : ∀ u v, (pairing m).bit (p u) (q v) = false)
    (h₂ : ∀ u v, (pairing m).bit (r u) (s v) = false)
    (h₃ : ∀ u v, (pairing m).bit (r v) (q u) = (pairing m).bit (p u) (s v)) :
    Prompt m (Pair m) :=
  ⟨translations p q h₁,translations r s h₂,fun u v => weyl_comm _ _ _ _ (h₃ u v)⟩

end

end MIPStar.GapFormal.Square
