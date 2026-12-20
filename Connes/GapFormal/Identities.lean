import Connes.GapFormal.Prompts

/-! Dinur/paper/squaremeasure.tex. The five nontrivial operator equalities
for the honest square, in the order in which each product is measured. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K]

/-- The two top-row phase actions multiply to the first action of column three (sec:square). -/
lemma joinZ (u : Bits m) : (top m).a.M u * (top m).b.M u = (east m).a.M u := by
  change weyl (u,0) 0 * weyl (0,u) 0 = weyl (u,u) 0
  rw [weyl_mul,(pairing m).zero_right]
  simp [sgn]

/-- The two middle-row shifts multiply to the second action of column three (sec:square). -/
lemma joinX (w : Bits m) : (middle m).a.M w * (middle m).b.M w = (east m).b.M w := by
  change weyl 0 (0,w) * weyl 0 (w,0) = weyl 0 (w,w)
  rw [weyl_mul,(pairing m).zero_left]
  simp [sgn]

variable (W : Family m K n) (z : Labels K) (v : Bits m)

/-- Combine the first column's chart masks into the first labeled row action (sec:square). -/
lemma joinG : (west m).a.M (W.charts.geometry.left z v) *
    (west m).b.M (W.charts.geometry.right z v) = (bottom W z).a.M v := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  change weyl (u,0) 0 * weyl 0 (0,w) = weyl (u,0) (0,w)
  rw [weyl_mul,(pairing m).zero_left]
  simp [sgn]

/-- Combine the second column's chart masks into the second labeled row action (sec:square). -/
lemma joinH : (center m).a.M (W.charts.geometry.left z v) *
    (center m).b.M (W.charts.geometry.right z v) = (bottom W z).b.M v := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  change weyl (0,u) 0 * weyl 0 (w,0) = weyl (0,u) (w,0)
  rw [weyl_mul,(pairing m).zero_left]
  simp [sgn]

/-- The sign in cell 33 is exactly the crossing of X₂(w) and Z₂(u) (sec:square). -/
theorem twist : (bottom W z).a.M v * (bottom W z).b.M v =
    sgn ((dot m).bit (W.charts.geometry.left z v) (W.charts.geometry.right z v)) •
      ((east m).a.M (W.charts.geometry.left z v) *
        (east m).b.M (W.charts.geometry.right z v)) := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  change weyl (u,0) (0,w) * weyl (0,u) (w,0) =
    sgn ((dot m).bit u w) • (weyl (u,u) 0 * weyl 0 (w,w))
  rw [weyl_mul,weyl_mul,(pairing m).zero_left]
  have hs : (pairing m).bit (0,u) (0,w) = (dot m).bit u w := by
    change ((dot m).bit 0 0 ^^ _) = _
    rw [(dot m).zero_left,Bool.false_xor]
  rw [hs, show sgn false = 1 from rfl,one_smul]
  simp

/-- Two projections that overlap cannot have opposite eigenvalues of the same self-adjoint
observable (sec:square). -/
theorem same_sign {ι A B : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]
    {P : Projectors A ι} {Q : Projectors B ι} {a : A} {b : B} {M : Op ι} {p q : Bool}
    (h : P.E a * Q.E b ≠ 0) (hm : Mᴴ = M)
    (hl : M * P.E a = sgn p • P.E a) (hr : M * Q.E b = sgn q • Q.E b) : p = q := by
  have e := congrArg Matrix.conjTranspose hl
  rw [conjTranspose_mul,proj_star,hm,conjTranspose_smul,star_trivial,proj_star] at e
  have he : sgn p • (P.E a * Q.E b) = sgn q • (P.E a * Q.E b) := by
    rw [← Matrix.smul_mul,← e,Matrix.mul_assoc,hr,Matrix.mul_smul]
  have hv : sgn p = sgn q := by
    by_contra hn
    exact smul_ne_zero (sub_ne_zero.mpr hn) h ((sub_smul _ _ _).trans (sub_eq_zero.mpr he))
  cases p <;> cases q <;> first | rfl | norm_num [sgn] at hv

#print axioms twist
#print axioms same_sign
end MIPStar.GapFormal.Square
