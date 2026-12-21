import Connes.GapFormal.GaitTests
import Connes.GapFormal.SquarePlay

/-! costfree.tex. Pairing two actions on field-valued words (sec:freegame). -/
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

section

/-- The direct-sum binary pairing. -/
def pairing (p : Pairing F V) : Twist (V × V) where
  bit x y := p.twist.bit x.1 y.1 ^^ p.twist.bit x.2 y.2
  left w := ((show Parity fun x : (V × V) => p.twist.bit x.1 w.1 from
    fun x y => p.twist.left w.1 x.1 y.1).xor (show Parity fun x : (V × V) =>
      p.twist.bit x.2 w.2 from fun x y => p.twist.left w.2 x.2 y.2))
  right u := ((show Parity fun y : (V × V) => p.twist.bit u.1 y.1 from
    fun x y => p.twist.right u.1 x.1 y.1).xor (show Parity fun y : (V × V) =>
      p.twist.bit u.2 y.2 from fun x y => p.twist.right u.2 x.2 y.2))

omit [Fintype V] [DecidableEq V] in
/-- The two-register binary pairing separates its inputs. -/
theorem pairing_inj (p : Pairing F V) : Function.Injective (pairing p).bit := by
  intro u v h
  apply Prod.ext
  · apply p.injective
    funext z
    simpa [pairing,p.twist.zero_right] using congrFun h (z,0)
  · apply p.injective
    funext z
    simpa [pairing,p.twist.zero_right] using congrFun h (0,z)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Two commuting lists define one prompt. -/
structure Prompt (_p : Pairing F V) (ι : Type) [Fintype ι] [DecidableEq ι] where
  a : Action (V) ι
  b : Action (V) ι
  comm : ∀ u w, a.M u * b.M w = b.M w * a.M u

namespace Prompt
variable {p} (P : Prompt p ι)

/-- The action on all pairs of masks. -/
def joint : Action (V × V) ι where
  M v := P.a.M v.1 * P.b.M v.2
  zero := by rw [Prod.fst_zero,Prod.snd_zero,P.a.zero,P.b.zero,Matrix.one_mul]
  add u v := by
    rw [Prod.fst_add,Prod.snd_add,P.a.add,P.b.add,Matrix.mul_assoc,
      ← Matrix.mul_assoc (P.a.M v.1),P.comm, Matrix.mul_assoc,Matrix.mul_assoc]
  star v := by rw [conjTranspose_mul,P.a.star,P.b.star,P.comm]

/-- Both outcomes of the prompt. -/
def measure : Projectors (V × V) ι := P.joint.measure (pairing p) (pairing_inj p)

omit [DecidableEq V] in
/-- The first spectral value. -/
theorem fst (u : V) (a : (V × V)) :
    P.a.M u * P.measure.E a = sgn (p.twist.bit u a.1) • P.measure.E a := by
  have h := P.joint.eigen (pairing p) (u,0) a
  change (P.a.M u * P.b.M 0) * P.measure.E a =
    sgn (p.twist.bit u a.1 ^^ p.twist.bit 0 a.2) • P.measure.E a at h
  simpa [P.b.zero,p.twist.zero_left] using h

omit [DecidableEq V] in
/-- The second spectral value. -/
theorem snd (u : V) (a : (V × V)) :
    P.b.M u * P.measure.E a = sgn (p.twist.bit u a.2) • P.measure.E a := by
  have h := P.joint.eigen (pairing p) (0,u) a
  change (P.a.M 0 * P.b.M u) * P.measure.E a =
    sgn (p.twist.bit 0 a.1 ^^ p.twist.bit u a.2) • P.measure.E a at h
  simpa [P.a.zero,p.twist.zero_left] using h

omit [DecidableEq V] in
/-- Parity of two entries, with arbitrary masks. -/
theorem both (u w : V) (a : (V × V)) :
    P.a.M u * P.b.M w * P.measure.E a =
      sgn (p.twist.bit u a.1 ^^ p.twist.bit w a.2) • P.measure.E a :=
  P.joint.eigen (pairing p) (u,w) a

end Prompt

end

/-! Weyl operators for two seed registers (sec:freegame). -/
section

/-- Z(b)X(q), on the pair of m-bit registers. -/
def weyl (b q : (V × V)) : Op (V × V) :=
  Matrix.of fun i j => if i+q = j then (sgn ((pairing p).bit b i) : ℂ) else 0

omit [Fintype V] in
/-- The zero Weyl parameters give the identity. -/
lemma weyl_zero : weyl p 0 0 = 1 := by
  ext i j
  simp [weyl, one_apply, (pairing p).zero_left, sgn]

/-- The exact sign introduced when moving the second phase through the first translation. -/
theorem weyl_mul (b q r s : (V × V)) :
    weyl p b q * weyl p r s = sgn ((pairing p).bit r q) • weyl p (b+r) (q+s) := by
  ext i j
  simp only [weyl,Matrix.mul_apply,of_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    mem_univ, if_true, Matrix.smul_apply, Complex.real_smul, add_assoc,
    (pairing p).right r i q, (pairing p).left i b r,sgn_xor,Complex.ofReal_mul]
  split_ifs <;> ring

omit [Fintype V] in
/-- When the two masks are orthogonal the signed translation is self-adjoint. -/
lemma weyl_star (b q : (V × V)) (h : (pairing p).bit b q = false) :
    (weyl p b q)ᴴ = weyl p b q := by
  ext i j
  have he : j+q = i ↔ i+q = j := by
    constructor <;> intro e <;> rw [← e,add_assoc,(pairing p).two (pairing_inj p) q,add_zero]
  simp only [weyl,conjTranspose_apply,of_apply,he]
  split_ifs with e
  · rw [← e,(pairing p).right,h,Bool.xor_false,Complex.star_def,Complex.conj_ofReal]
  · exact star_zero _

/-- Compute the commutation sign of two Weyl operators. -/
lemma weyl_comm (b q r s : (V × V)) (h : (pairing p).bit r q = (pairing p).bit b s) :
    weyl p b q * weyl p r s = weyl p r s * weyl p b q := by
  rw [weyl_mul,weyl_mul,h,add_comm b,add_comm q]

/-- A linear family of signed translations without any internal sign. -/
def translations (b q : V →+ (V × V))
    (h : ∀ u v, (pairing p).bit (b u) (q v) = false) : Action V (V × V) where
  M u := weyl p (b u) (q u)
  zero := by rw [map_zero,map_zero,weyl_zero]
  add u v := by rw [weyl_mul,h,show sgn false = 1 from rfl,one_smul,map_add,map_add]
  star u := weyl_star p _ _ (h u u)

/-- Any two such lists with equal cross signs form a valid prompt. -/
def prompt (b q r s : V →+ (V × V))
    (h₁ : ∀ u v, (pairing p).bit (b u) (q v) = false)
    (h₂ : ∀ u v, (pairing p).bit (r u) (s v) = false)
    (h₃ : ∀ u v, (pairing p).bit (r v) (q u) = (pairing p).bit (b u) (s v)) :
    Prompt p (V × V) :=
  ⟨translations p b q h₁,translations p r s h₂,fun u v => weyl_comm p _ _ _ _ (h₃ u v)⟩

end

/-! The six commuting lists for the field incidence planes (sec:freegame). -/
section

/-- Embed a vector in the first register. -/
def oneReg : V →+ (V × V) where
  toFun u := (u,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero _).symm

/-- Embed a vector in the second register. -/
def twoReg : V →+ (V × V) where
  toFun u := (0,u)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

/-- Use the same vector in both registers. -/
def doubleReg : V →+ (V × V) where
  toFun u := (u,u)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Fintype V] [DecidableEq V] in
/-- First and second register vectors have trivial pairing. -/
lemma separate₁ (u v : V) : (pairing p).bit (oneReg u) (twoReg v) = false := by
  change (p.twist.bit u 0 ^^ p.twist.bit 0 v) = _
  rw [p.twist.zero_left,p.twist.zero_right]; rfl

omit [Fintype V] [DecidableEq V] in
/-- The reverse pairing between separate registers is also trivial. -/
lemma separate₂ (u v : V) : (pairing p).bit (twoReg u) (oneReg v) = false := by
  change (p.twist.bit 0 v ^^ p.twist.bit u 0) = _
  rw [p.twist.zero_left,p.twist.zero_right]; rfl

/-- Z on the first and second register respectively. -/
def top (p : Pairing F V) : Prompt p (V × V) :=
  prompt p oneReg 0 twoReg 0 (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => ((pairing p).zero_right _).trans ((pairing p).zero_right _).symm)

/-- X on the second and first register respectively. -/
def middle (p : Pairing F V) : Prompt p (V × V) :=
  prompt p 0 twoReg 0 oneReg (fun _ _ => (pairing p).zero_left _)
    (fun _ _ => (pairing p).zero_left _)
    (fun _ _ => ((pairing p).zero_left _).trans ((pairing p).zero_left _).symm)

/-- Column 1. -/
def west (p : Pairing F V) : Prompt p (V × V) :=
  prompt p oneReg 0 0 twoReg (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_left _)
    (fun u v => ((pairing p).zero_left _).trans (separate₁ p u v).symm)

/-- Column 2. -/
def center (p : Pairing F V) : Prompt p (V × V) :=
  prompt p twoReg 0 0 oneReg (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_left _)
    (fun u v => ((pairing p).zero_left _).trans (separate₂ p u v).symm)

/-- Column 3. -/
def east (p : Pairing F V) : Prompt p (V × V) :=
  prompt p doubleReg 0 0 doubleReg (fun _ _ => (pairing p).zero_right _)
    (fun _ _ => (pairing p).zero_left _)
    (fun u v => ((pairing p).zero_left _).trans (Bool.xor_self (p.twist.bit u v)).symm)

/-- The two commuting representations on the parameterized subspace. -/
def bottom (S : Plane p) : Prompt p (V × V) :=
  let α := S.u.toAddMonoidHom
  let q := S.w.toAddMonoidHom
  prompt p (oneReg.comp α) (twoReg.comp q) (twoReg.comp α) (oneReg.comp q)
    (fun u v => separate₁ p (α u) (q v)) (fun u v => separate₂ p (α u) (q v))
    (by
      intro u v
      change (p.twist.bit 0 0 ^^ p.twist.bit (α v) (q u)) =
        (p.twist.bit (α u) (q v) ^^ p.twist.bit 0 0)
      rw [p.twist.zero_left, Bool.false_xor, Bool.xor_false]
      exact S.compatible v u)

end

/-! The shared operators and the sign at cell 33 (sec:freegame). -/
section

/-- Multiply the two first-row characters to obtain the third-column character. -/
lemma joinZ (u : V) : (top p).a.M u * (top p).b.M u = (east p).a.M u := by
  change weyl p (u,0) 0 * weyl p (0,u) 0 = weyl p (u,u) 0
  rw [weyl_mul,(pairing p).zero_right]
  simp [sgn]

/-- Multiply the two second-row characters to obtain the other third-column character. -/
lemma joinX (w : V) : (middle p).a.M w * (middle p).b.M w = (east p).b.M w := by
  change weyl p 0 (0,w) * weyl p 0 (w,0) = weyl p 0 (w,w)
  rw [weyl_mul,(pairing p).zero_left]
  simp [sgn]

variable (S : Plane p) (v : V)

/-- Combine the first column characters on the selected plane. -/
lemma joinG : (west p).a.M (S.u v) *
    (west p).b.M (S.w v) = (bottom p S).a.M v := by
  let u := S.u v
  let w := S.w v
  change weyl p (u,0) 0 * weyl p 0 (0,w) = weyl p (u,0) (0,w)
  rw [weyl_mul,(pairing p).zero_left]
  simp [sgn]

/-- Combine the second column characters on the selected plane. -/
lemma joinH : (center p).a.M (S.u v) *
    (center p).b.M (S.w v) = (bottom p S).b.M v := by
  let u := S.u v
  let w := S.w v
  change weyl p (0,u) 0 * weyl p 0 (w,0) = weyl p (0,u) (w,0)
  rw [weyl_mul,(pairing p).zero_left]
  simp [sgn]

/-- The sign in cell 33 is exactly the crossing of X₂(w) and Z₂(u). -/
theorem twist : (bottom p S).a.M v * (bottom p S).b.M v =
    sgn (p.twist.bit (S.u v) (S.w v)) •
      ((east p).a.M (S.u v) *
        (east p).b.M (S.w v)) := by
  let u := S.u v
  let w := S.w v
  change weyl p (u,0) (0,w) * weyl p (0,u) (w,0) =
    sgn (p.twist.bit u w) • (weyl p (u,u) 0 * weyl p 0 (w,w))
  rw [weyl_mul,weyl_mul,(pairing p).zero_left]
  have hs : (pairing p).bit (0,u) (0,w) = p.twist.bit u w := by
    change (p.twist.bit 0 0 ^^ _) = _
    rw [p.twist.zero_left,Bool.false_xor]
  rw [hs, show sgn false = 1 from rfl,one_smul]
  simp

end

/-! Agreements on the first two rows (sec:freegame). -/

omit [Fintype V] [DecidableEq V] in
/-- Equality of all binary characters distinguishes the vector labels. -/
lemma distinguish {a b : V} (h : ∀ k, p.twist.bit k a = p.twist.bit k b) : a = b := by
  apply p.injective
  funext k
  rw [p.symmetric a k,p.symmetric b k,h]

variable {a b : V × V}

/-- Overlapping outcomes agree in the first row and first column. -/
lemma pass11 (h : ((top p).measure.E a) * ((west p).measure.E b) ≠ 0) :
    a.1 = b.1 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(top p).measure) (Q:=(west p).measure) (a:=a) (b:=b)
    h ((west p).a.star k) ((top p).fst k a) ((west p).fst k b)

/-- Overlapping outcomes agree in the first row and second column. -/
lemma pass12 (h : ((top p).measure.E a) * ((center p).measure.E b) ≠ 0) :
    a.2 = b.1 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(top p).measure) (Q:=(center p).measure) (a:=a) (b:=b)
    h ((center p).a.star k) ((top p).snd k a) ((center p).fst k b)

/-- Overlapping outcomes agree in the second row and first column. -/
lemma pass21 (h : ((middle p).measure.E a) * ((west p).measure.E b) ≠ 0) :
    a.1 = b.2 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(middle p).measure) (Q:=(west p).measure) (a:=a) (b:=b)
    h ((west p).b.star k) ((middle p).fst k a) ((west p).snd k b)

/-- Overlapping outcomes agree in the second row and second column. -/
lemma pass22 (h : ((middle p).measure.E a) * ((center p).measure.E b) ≠ 0) :
    a.2 = b.2 := by
  refine distinguish p fun k => ?_
  exact same_sign (P:=(middle p).measure) (Q:=(center p).measure) (a:=a) (b:=b)
    h ((center p).b.star k) ((middle p).snd k a) ((center p).snd k b)

/-- The first row sum matches the first component of the last column. -/
lemma pass13 (h : ((top p).measure.E a) * ((east p).measure.E b) ≠ 0) :
    Tile.fuse a = b.1 := by
  refine distinguish p fun k => ?_
  have hl := (top p).both k k a
  rw [joinZ] at hl
  rw [Tile.fuse,p.twist.right]
  exact same_sign (P:=(top p).measure) (Q:=(east p).measure) (a:=a) (b:=b)
    h ((east p).a.star k) hl ((east p).fst k b)

/-- The second row sum matches the second component of the last column. -/
lemma pass23 (h : ((middle p).measure.E a) * ((east p).measure.E b) ≠ 0) :
    Tile.fuse a = b.2 := by
  refine distinguish p fun k => ?_
  have hl := (middle p).both k k a
  rw [joinX] at hl
  rw [Tile.fuse,p.twist.right]
  exact same_sign (P:=(middle p).measure) (Q:=(east p).measure) (a:=a) (b:=b)
    h ((east p).b.star k) hl ((east p).snd k b)

end MIPStar.GapFormal.ScalePrice.Bell
