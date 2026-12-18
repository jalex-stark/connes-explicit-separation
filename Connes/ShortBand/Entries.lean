module

public import Connes.ShortBand.Mass

@[expose] public section
/-!
# Compressed matrix entries

A class representative minimizes the short charge. Its polar links
need not fill the same initial projection. The missing initial mass
is accounted for before estimating the line angle.
-/
namespace MIPStar.Connes.ShortBand
open ThomGame.Analysis ShortPole ShortLine Finset
open Bands (mass mass_pos mass_mono exchange gram subtract)
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder CStarAlgebra
noncomputable section

variable {m : ℕ} [NeZero m] {I : Type} [Fintype I] [DecidableEq I]

namespace Data.Anchor

variable {d : Data m I} (a : d.Anchor)

abbrev src (i : d.S) := d.block (a.o i)
abbrev x (i : d.S) := (a.link i).U
abbrev entry (i j : d.S) := a.x i * star (a.x j)

theorem source (i : d.S) : IsStarProjection (a.src i) := d.projection _
theorem positive (i : d.S) : 0 < mass (a.src i) := d.t.pos _

theorem support (i j : d.S) :
    d.block i * a.entry i j = a.entry i j ∧ a.entry i j * d.block j = a.entry i j :=
  matrixIsometryUnit_support d.block a.x d.proj (fun i => (a.link i).left) i j

theorem disjoint {i j : d.S} (h : a.o i ≠ a.o j) : a.entry i j = 0 :=
  matrixIsometryUnit_zero_of_initial_orthogonal (a.source j)
    (a.link i).right (a.link j).right (d.orthogonal fun he => h (Subtype.ext he))

theorem related {i j : d.S} (h : a.o i = a.o j) :
    (1-2*(d.rad i+d.rad j))*mass (a.src i) ≤ hsNorm (a.entry i j)^2 ∧
    matrixChannelEnergy d.t.F.toLinearMap (a.entry i j) ≤ 32/5*(d.rad i+d.rad j)*mass (a.src i) := by
  have aux (p q : d.S) (hp : p = q) (u : Link d.t i.val p.val (d.rad i))
      (v : Link d.t j.val q.val (d.rad j)) :
      (1-2*(d.rad i+d.rad j))*mass (d.block p) ≤ hsNorm (u.U*star v.U)^2 ∧
      matrixChannelEnergy d.t.F.toLinearMap (u.U*star v.U) ≤ 32/5*(d.rad i+d.rad j)*mass (d.block p) := by
    subst q
    exact ⟨u.shared v (d.small i) (d.small j),
      u.bound v (d.rad_pos i).le (d.rad_pos j).le (d.small i) (d.small j)⟩
  exact aux (a.o i) (a.o j) h (a.link i) (a.link j)

theorem full {i j : d.S} (h : a.o i = a.o j) :
    (1-2*(d.rad i+d.rad j))*mass (a.src i) ≤ hsNorm (a.entry i j)^2 :=
  (a.related h).1

theorem large {i j : d.S} (h : a.o i = a.o j) :
    7/8 * mass (a.src i) ≤ hsNorm (a.entry i j)^2 :=
  (mul_le_mul_of_nonneg_right (by linarith only [d.small i,d.small j])
    (a.positive i).le).trans (a.full h)

theorem half {i j : d.S} (h : a.o i = a.o j) :
    mass (a.src i) / 2 ≤ hsNorm (a.entry i j)^2 := by
  linarith only [a.large h,a.positive i]

theorem nonzero (i j : d.S) : a.entry i j ≠ 0 ↔ d.high i j := by
  rw [a.same]
  refine ⟨fun h => by_contra fun hn => h (a.disjoint hn),?_⟩
  intro h hz
  have he := a.half h
  rw [hz,hsNorm_zero] at he
  linarith only [a.positive i,he]

theorem energy (i j : d.S) :
    matrixChannelEnergy d.t.F.toLinearMap (a.entry i j) ≤
      15/2*(d.rad i+d.rad j)*hsNorm (a.entry i j)^2 := by
  by_cases h : a.o i = a.o j
  · have hp := add_nonneg (d.rad_pos i).le (d.rad_pos j).le
    linarith only [(a.related h).2,mul_le_mul_of_nonneg_left (a.large h) hp,
      mul_nonneg hp (a.positive i).le]
  rw [a.disjoint h,matrixChannelEnergy,hsNorm_zero,star_zero,zero_mul,normalizedTrace_zero]
  norm_num

end Data.Anchor

end
end MIPStar.Connes.ShortBand
