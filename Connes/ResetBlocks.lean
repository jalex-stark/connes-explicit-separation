module

public import Connes.ResetCorner
public import Connes.GyzInterface

@[expose] public section
/-! RESET §5. Simultaneous repair on an arbitrary orthogonal family.
The auxiliary alphabet is the product of the individual alphabets. -/
namespace MIPStar.Connes.Reset

open Matrix Finset ThomGame.Analysis
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator CStarAlgebra
noncomputable section

variable {m n : ℕ} {E D : Fin n → CMatrix m}

/-- Uniform integration of a function of one entry of a dependent tuple. -/
theorem marginal {β : Fin n → Type} [∀ i, Fintype (β i)] (i : Fin n)
    (f : β i → ℝ) (a : ℝ)
    (h : (Fintype.card (β i) : ℝ) * a ≤ 2 * ∑ s, f s) :
    (Fintype.card (∀ j, β j) : ℝ) * a ≤ 2 * ∑ s : (∀ j, β j), f (s i) := by
  let W := ∀ j : { j // j ≠ i }, β j
  let e := Equiv.piSplitAt i β
  have l : (∑ s : (∀ j, β j), f (s i)) = ∑ t : β i × W, f t.1 :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,l,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  have z := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ Fintype.card W by positivity)
  convert z using 1 <;> ring

structure System (E D : Fin n → CMatrix m) where
  proj : ∀ i, IsStarProjection (E i)
  orth : Pairwise (fun i j => E i * E j = 0)
  full : ∑ i, E i = 1
  pos : ∀ i, 0 ≤ D i
  small : ∀ i, D i ≤ E i
  mix : ∀ i, Pool (E i)

namespace System
variable (S : System E D)

abbrev Ω := ∀ i, (S.mix i).Ω

def piece (s : S.Ω) (i : Fin n) := (S.mix i).V (s i) * CFC.sqrt (D i)
def op (s : S.Ω) := ∑ i, S.piece s i

theorem left (s : S.Ω) (i : Fin n) : E i * S.piece s i = S.piece s i := by
  rw [piece,← Matrix.mul_assoc,(S.mix i).left]

theorem right (s : S.Ω) (i : Fin n) : S.piece s i * E i = S.piece s i := by
  rw [piece,Matrix.mul_assoc,(supported (S.proj i) (S.pos i) (S.small i)).2]

theorem corners (s : S.Ω) (i : Fin n) :
    E i * S.op s = S.piece s i ∧ S.op s * E i = S.piece s i := by
  constructor
  · rw [op,Matrix.mul_sum,sum_eq_single i]
    · exact S.left s i
    · intro j _ h
      rw [← S.left s j,← Matrix.mul_assoc,S.orth h.symm,Matrix.zero_mul]
    · simp
  · rw [op,Matrix.sum_mul,sum_eq_single i]
    · exact S.right s i
    · intro j _ h
      rw [← S.right s j,Matrix.mul_assoc,S.orth h,Matrix.mul_zero]
    · simp

theorem commute (s : S.Ω) (i : Fin n) : Commute (E i) (S.op s) :=
  (S.corners s i).1.trans (S.corners s i).2.symm

theorem squares (s : S.Ω) : (S.op s)ᴴ * S.op s = ∑ i, D i := by
  rw [op,matrixCorner_sum_gram E _ S.proj S.orth (S.left s)]
  apply sum_congr rfl
  intro i _
  rw [piece,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ ((S.mix i).V (s i))ᴴ,
    (S.mix i).init,Matrix.mul_assoc,(supported (S.proj i) (S.pos i) (S.small i)).1,
    (CFC.sqrt_nonneg _).isSelfAdjoint.isHermitian.eq,CFC.sqrt_mul_sqrt_self _ (S.pos i)]

private theorem bounded {W : CMatrix m} (g : star W * W ≤ 1) : matrixOpNorm W ≤ 1 := by
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg W)).mpr g
  rw [CStarRing.norm_star_mul_self] at h
  change matrixOpNorm W * matrixOpNorm W ≤ 1 at h
  nlinarith [matrixOpNorm_nonneg W]

theorem norm (s : S.Ω) : matrixOpNorm (S.op s) ≤ 1 := by
  apply bounded
  rw [Matrix.star_eq_conjTranspose,S.squares]
  exact (sum_le_sum (s := univ) (fun i _ => S.small i)).trans_eq S.full

theorem cost (s : S.Ω) : hsNorm (S.op s)^2 = ∑ i, (normalizedTrace (D i)).re := by
  rw [← gram,S.squares]
  simp only [normalizedTrace,Complex.div_natCast_re,Matrix.trace_sum,Complex.re_sum,sum_div]

theorem detect (i : Fin n) (X : CMatrix m) (x : 0 ≤ X)
    (u : E i * X = X) (r : 2*X.rank ≤ (E i).rank) :
    Fintype.card S.Ω * (normalizedTrace (D i * (X*X))).re ≤
      2 * ∑ s : S.Ω, hsNorm (br (S.op s) X)^2 := by
  have v : X * E i = X := by
    simpa only [StarMul.star_mul,x.isSelfAdjoint.star_eq,(S.proj i).isSelfAdjoint.star_eq] using
      congrArg star u
  have f (s : S.Ω) : br (S.op s) X = br (S.piece s i) X := by
    rw [br,br,← (S.corners s i).2,Matrix.mul_assoc _ (E i),u,
      ← (S.commute s i).eq,← Matrix.mul_assoc X (E i),v]
  simp only [f]
  exact marginal (β := fun j => (S.mix j).Ω) i
    (fun t => hsNorm (br ((S.mix i).V t * CFC.sqrt (D i)) X)^2) _
    ((S.mix i).detect (S.proj i) (S.pos i) (S.small i) x u r)

#print axioms detect
#print axioms cost
end System
end
end MIPStar.Connes.Reset
