import Connes.GapFormal.FolioControlled

/-! costfree.tex. Reading the first register on overlapping projections. -/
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

omit [AddCommGroup V] [Fintype Q] in
/-- Overlapping readout bands force equality of the two values (sec:freegame). -/
lemma overlap {A B : Type} [Fintype A] [Fintype B] {M : Projectors A (V × V)}
    {N : Projectors B (V × V)} {a : A} {b : B} {q r : Q}
    (h : M.E a * N.E b ≠ 0)
    (e : band f q * M.E a = M.E a) (d : band f r * N.E b = N.E b) : q = r := by
  have g := congrArg Matrix.conjTranspose e
  rw [conjTranspose_mul,band_star,proj_star] at g
  by_contra hx
  apply h
  rw [← g,← d,Matrix.mul_assoc,← Matrix.mul_assoc (band f q),
    band_zero f hx,Matrix.zero_mul,Matrix.mul_zero]

/-- Nonzero overlap of projections is symmetric (sec:freegame). -/
lemma reflected {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} {a : A} {b : B}
    (h : M.E a * N.E b ≠ 0) : N.E b * M.E a ≠ 0 := by
  intro e
  apply h
  simpa only [conjTranspose_mul,proj_star,conjTranspose_zero] using
    congrArg Matrix.conjTranspose e

/-- Compute the phase action on one matrix entry (sec:freegame). -/
lemma z_entry (E : Op (V × V)) (k : V) (i j : V × V) :
    (z p k * E) i j = sgn (p.twist.bit k i.1) • E i j := by
  simp only [z,weyl,Matrix.mul_apply,of_apply,add_zero,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,Complex.real_smul,pairing,p.twist.zero_left,
    Bool.xor_false]

omit [Fintype Q] in
/-- A known first-register character fixes the corresponding readout band (sec:freegame). -/
lemma read_seed (E : Op (V × V)) (a : V)
    (h : ∀ k, z p k * E = sgn (p.twist.bit k a) • E) :
    band f (f a) * E = E := by
  ext i j
  rw [band,diagonal_mul]
  by_cases w : E i j = 0
  · rw [w,mul_zero]
  have hi : i.1 = a := by
    apply distinguish p
    intro k
    have t := z_entry p E k i j
    rw [h,Matrix.smul_apply] at t
    have hn : sgn (p.twist.bit k a) = sgn (p.twist.bit k i.1) := by
      by_contra e
      exact smul_ne_zero (sub_ne_zero.mpr e) w ((sub_smul _ _ _).trans (sub_eq_zero.mpr t))
    cases e : p.twist.bit k i.1 <;> cases d : p.twist.bit k a <;>
      first | rfl | norm_num [e,d,sgn] at hn
  rw [hi,if_pos rfl,one_mul]

#print axioms overlap
#print axioms reflected
#print axioms read_seed
end MIPStar.GapFormal.ScalePrice.Bell
