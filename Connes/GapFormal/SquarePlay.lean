import Connes.Dinur.BridgePath.Signs
import Connes.GapFormal.Weyl
import Connes.GapFormal.Closed

/-! Dinur/paper/squaremeasure.tex. Perfect mirrors for an arbitrary list of
finite projective measurements from the maximally entangled state (sec:square). -/
noncomputable section
namespace MIPStar.GapFormal.Square

section
open MIPStar.Connes.Dinur Bridge BridgePath Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

variable {ι A Z : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]

/-- The normalized vectorization of the identity. -/
def bell (ι : Type) [Fintype ι] [DecidableEq ι] (i : ι × ι) : ℂ :=
  if i.1 = i.2 then (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) else 0

/-- The vector shared by the mirrored projective measurements has unit norm. -/
lemma bell_norm : star (bell ι) ⬝ᵥ bell ι = 1 := by
  have h : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : ∀ i : ι × ι, star (bell ι i) * bell ι i =
      if i.1 = i.2 then (Fintype.card ι : ℂ)⁻¹ else 0 := by
    intro i
    by_cases e : i.1 = i.2
    · simp only [bell,e,if_true]
      rw [Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Complex.ofReal_inv, Complex.ofReal_natCast]
    · simp [bell,e]
  simp only [dotProduct,Pi.star_apply,hs,Fintype.sum_prod_type]
  simp [h]

omit [Nonempty ι] in
/-- Bob's transpose can be moved to the right of Alice's matrix. -/
lemma bell_apply (M N : Op ι) (i : ι × ι) :
    ((M ⊗ₖ Nᵀ) *ᵥ bell ι) i =
      (M*N) i.1 i.2 * (((Real.sqrt (Fintype.card ι))⁻¹ : ℝ) : ℂ) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, bell, mul_ite, mul_apply, sum_mul]

/-- Both players measure the same list, in transposed bases. -/
def bellStrategy (P : Z → Projectors A ι) : QStrategy Z Z A A ι ι where
  ψ := bell ι
  norm_ψ := bell_norm
  alice z := ⟨(P z).E,fun a => ((P z).pos a).posSemidef,(P z).sum⟩
  bob z := ⟨fun a => ((P z).E a)ᵀ,fun a => ((P z).pos a).posSemidef.transpose,by
    rw [← transpose_sum,(P z).sum,transpose_one]⟩

/-- Support criterion used for perfect consistency across different prompts. -/
theorem bell_support (P : Z → Projectors A ι) {x y : Z} {a b : A}
    (h : (bellStrategy P).corr x y a b ≠ 0) : (P x).E a * (P y).E b ≠ 0 := by
  intro hz
  have hv : ((P x).E a ⊗ₖ ((P y).E b)ᵀ) *ᵥ bell ι = 0 := by
    funext i
    rw [bell_apply,hz]
    simp
  apply h
  simp only [QStrategy.corr,bellStrategy,hv,dotProduct_zero,Complex.zero_re]

/-- The opposite lists define a genuine synchronous commuting resource. -/
def entangled [Fintype Z] (P : Z → Projectors A ι) : Synchronous Z A where
  corr := (bellStrategy P).corr
  qc_mem := ⟨_,_,_,_,(bellStrategy P).toCo,(bellStrategy P).corr_toCo⟩
  agree z a b h := by
    by_contra hn
    exact bell_support P h (proj_orthogonal (P z) a b hn)

end

/-! Dinur/paper/squaremeasure.tex. The six kinds of honest prompt.
Cross signs of row three cancel by isotropy, those of column three by doubling (sec:square). -/
section
open MIPStar.Connes.Dinur Bridge BridgePath Affine
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K] {H : Type}

/-- Put a mask on the first register only. -/
def oneReg (m : ℕ) : Bits m →+ Pair m where
  toFun u := (u,0)
  map_zero' := rfl
  map_add' _ _ := Prod.ext rfl (add_zero _).symm

/-- Put a mask on the second register only. -/
def twoReg (m : ℕ) : Bits m →+ Pair m where
  toFun u := (0,u)
  map_zero' := rfl
  map_add' _ _ := Prod.ext (add_zero _).symm rfl

/-- Apply one mask to both registers. -/
def doubleReg (m : ℕ) : Bits m →+ Pair m where
  toFun u := (u,u)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A first-register mask pairs trivially with a second-register mask. -/
lemma separate₁ (u v : Bits m) : (pairing m).bit (oneReg m u) (twoReg m v) = false := by
  change ((dot m).bit u 0 ^^ (dot m).bit 0 v) = _
  rw [(dot m).zero_left,(dot m).zero_right]; rfl

/-- A second-register mask pairs trivially with a first-register mask. -/
lemma separate₂ (u v : Bits m) : (pairing m).bit (twoReg m u) (oneReg m v) = false := by
  change ((dot m).bit 0 v ^^ (dot m).bit u 0) = _
  rw [(dot m).zero_left,(dot m).zero_right]; rfl

/-- Z on the first and second register respectively. -/
def top (m : ℕ) : Prompt m (Pair m) :=
  prompt (oneReg m) 0 (twoReg m) 0 (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => ((pairing m).zero_right _).trans ((pairing m).zero_right _).symm)

/-- X on the second and first register respectively. -/
def middle (m : ℕ) : Prompt m (Pair m) :=
  prompt 0 (twoReg m) 0 (oneReg m) (fun _ _ => (pairing m).zero_left _)
    (fun _ _ => (pairing m).zero_left _)
    (fun _ _ => ((pairing m).zero_left _).trans ((pairing m).zero_left _).symm)

/-- Column 1. -/
def west (m : ℕ) : Prompt m (Pair m) :=
  prompt (oneReg m) 0 0 (twoReg m) (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_left _)
    (fun u v => ((pairing m).zero_left _).trans (separate₁ u v).symm)

/-- Column 2. -/
def center (m : ℕ) : Prompt m (Pair m) :=
  prompt (twoReg m) 0 0 (oneReg m) (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_left _)
    (fun u v => ((pairing m).zero_left _).trans (separate₂ u v).symm)

/-- Column 3. -/
def east (m : ℕ) : Prompt m (Pair m) :=
  prompt (doubleReg m) 0 0 (doubleReg m) (fun _ _ => (pairing m).zero_right _)
    (fun _ _ => (pairing m).zero_left _)
    (fun u v => ((pairing m).zero_left _).trans (Bool.xor_self ((dot m).bit u v)).symm)

variable (W : Family m K n)

/-- The two commuting representations on the parameterized subspace. -/
def bottom (z : Labels K) : Prompt m (Pair m) :=
  let p := W.charts.geometry.left z
  let q := W.charts.geometry.right z
  prompt ((oneReg m).comp p) ((twoReg m).comp q) ((twoReg m).comp p) ((oneReg m).comp q)
    (fun u v => separate₁ (p u) (q v)) (fun u v => separate₂ (p u) (q v))
    (by
      intro u v
      change ((dot m).bit 0 0 ^^ (dot m).bit (p v) (q u)) =
        ((dot m).bit (p u) (q v) ^^ (dot m).bit 0 0)
      rw [(dot m).zero_left, Bool.false_xor, Bool.xor_false]
      exact W.charts.geometry.symmetric z v u)

/-- Add a possible fourth prompt without changing the ordinary three. -/
def row (P : H → Prompt m (Pair m)) : Row H (Labels K) → Prompt m (Pair m)
  | .inl (.inl false) => top m
  | .inl (.inl true) => middle m
  | .inr z => bottom W z
  | .inl (.inr i) => P i

/-- Choose the column measurement, including any auxiliary prompt. -/
def column (P : H → Prompt m (Pair m)) : Col H → Prompt m (Pair m)
  | .inr false => west m
  | .inr true => center m
  | .inl (.inl _) => east m
  | .inl (.inr i) => P i

end

/-! Dinur/paper/squaremeasure.tex. The five nontrivial operator equalities
for the honest square, in the order in which each product is measured (sec:square). -/
section
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix

section
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K]

/-- The two top-row phase actions multiply to the first action of column three. -/
lemma joinZ (u : Bits m) : (top m).a.M u * (top m).b.M u = (east m).a.M u := by
  change weyl (u,0) 0 * weyl (0,u) 0 = weyl (u,u) 0
  rw [weyl_mul,(pairing m).zero_right]
  simp [sgn]

/-- The two middle-row shifts multiply to the second action of column three. -/
lemma joinX (w : Bits m) : (middle m).a.M w * (middle m).b.M w = (east m).b.M w := by
  change weyl 0 (0,w) * weyl 0 (w,0) = weyl 0 (w,w)
  rw [weyl_mul,(pairing m).zero_left]
  simp [sgn]

variable (W : Family m K n) (z : Labels K) (v : Bits m)

/-- Combine the first column's chart masks into the first labeled row action. -/
lemma joinG : (west m).a.M (W.charts.geometry.left z v) *
    (west m).b.M (W.charts.geometry.right z v) = (bottom W z).a.M v := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  change weyl (u,0) 0 * weyl 0 (0,w) = weyl (u,0) (0,w)
  rw [weyl_mul,(pairing m).zero_left]
  simp [sgn]

/-- Combine the second column's chart masks into the second labeled row action. -/
lemma joinH : (center m).a.M (W.charts.geometry.left z v) *
    (center m).b.M (W.charts.geometry.right z v) = (bottom W z).b.M v := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  change weyl (0,u) 0 * weyl 0 (w,0) = weyl (0,u) (w,0)
  rw [weyl_mul,(pairing m).zero_left]
  simp [sgn]

/-- The sign in cell 33 is exactly the crossing of X₂(w) and Z₂(u). -/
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
observable. -/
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

end

/-! Dinur/paper/squaremeasure.tex. Verify all nine comparisons, with
a common mirrored resource available on the two players' question sets (sec:square). -/
section
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K] {H : Type} (W : Family m K n)
    (P : H → Prompt m (Pair m)) {a b : Pair m}

/-- Overlap of the two spectral outcomes at a given cell. -/
abbrev Overlap (x : Row H (Labels K)) (y : Col H) (a b : Pair m) : Prop :=
  (row W P x).measure.E a * (column P y).measure.E b ≠ 0

/-- Overlap forces the top row and third column to report the same character. -/
lemma pass13 (h : Overlap W P r1 c3 a b) (v : Bits m) :
    leftView (H:=H) (L:=Labels K) r1 c3 a v = rightView (H:=H) W r1 c3 b v := by
  have hl := (top m).both v v a
  rw [joinZ] at hl
  exact same_sign (P:=(top m).measure) (Q:=(east m).measure) (a:=a) (b:=b)
    h ((east m).a.star v) hl ((east m).fst v b)

/-- Overlap forces the middle row and third column to report the same character. -/
lemma pass23 (h : Overlap W P r2 c3 a b) (v : Bits m) :
    leftView (H:=H) (L:=Labels K) r2 c3 a v = rightView (H:=H) W r2 c3 b v := by
  have hl := (middle m).both v v a
  rw [joinX] at hl
  exact same_sign (P:=(middle m).measure) (Q:=(east m).measure) (a:=a) (b:=b)
    h ((east m).b.star v) hl ((east m).snd v b)

/-- The labeled row agrees with the first column on the selected chart. -/
lemma pass31 (z : Labels K) (h : Overlap W P (r3 z) c1 a b) (v : Bits m) :
    leftView (H:=H) (r3 z) c1 a v = rightView (H:=H) W (r3 z) c1 b v := by
  have hr := (west m).both (W.charts.geometry.left z v) (W.charts.geometry.right z v) b
  rw [joinG W z v] at hr
  exact same_sign (P:=(bottom W z).measure) (Q:=(west m).measure) (a:=a) (b:=b)
    h ((bottom W z).a.star v) ((bottom W z).fst v a) hr

/-- The labeled row agrees with the second column on the selected chart. -/
lemma pass32 (z : Labels K) (h : Overlap W P (r3 z) c2 a b) (v : Bits m) :
    leftView (H:=H) (r3 z) c2 a v = rightView (H:=H) W (r3 z) c2 b v := by
  have hr := (center m).both (W.charts.geometry.left z v) (W.charts.geometry.right z v) b
  rw [joinH W z v] at hr
  exact same_sign (P:=(bottom W z).measure) (Q:=(center m).measure) (a:=a) (b:=b)
    h ((bottom W z).b.star v) ((bottom W z).snd v a) hr

/-- The right character has the extra sign at the twisted cell. -/
theorem pass33 (z : Labels K) (h : Overlap W P (r3 z) c3 a b) (v : Bits m) :
    leftView (H:=H) (r3 z) c3 a v = rightView (H:=H) W (r3 z) c3 b v := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  have hs : ((bottom W z).a.M v * (bottom W z).b.M v)ᴴ =
      (bottom W z).a.M v * (bottom W z).b.M v := (bottom W z).joint.star (v,v)
  refine same_sign (P:=(bottom W z).measure) (Q:=(east m).measure) (a:=a) (b:=b)
    h hs ((bottom W z).both v v a) ?_
  change _ * (east m).measure.E b =
    sgn ((dot m).bit u w ^^ ((dot m).bit u b.1 ^^ (dot m).bit w b.2)) • (east m).measure.E b
  rw [twist,Matrix.smul_mul,(east m).both,smul_smul]
  simp only [u,w,sgn_xor]

/-! Dinur/paper/squaremeasure.tex. Verify all nine comparisons, with
a common mirrored resource available on the two players' question sets (sec:square). -/
section

/-- Character equality holds as a function on the entire mask space. -/
theorem views {x : Row H (Labels K)} {y : Col H} (h : Overlap W P x y a b) :
    leftView x y a = rightView W x y b := by
  funext v
  rcases x with ((i|i)|z)
  · cases i <;> rcases y with ((⟨⟩|j)|j)
    · exact pass13 W P h v
    · rfl
    · cases j
      · exact same_sign (P:=(top m).measure) (Q:=(west m).measure) (a:=a) (b:=b)
          h ((top m).a.star v) ((top m).fst v a) ((west m).fst v b)
      · exact same_sign (P:=(top m).measure) (Q:=(center m).measure) (a:=a) (b:=b)
          h ((top m).b.star v) ((top m).snd v a) ((center m).fst v b)
    · exact pass23 W P h v
    · rfl
    · cases j
      · exact same_sign (P:=(middle m).measure) (Q:=(west m).measure) (a:=a) (b:=b)
          h ((middle m).a.star v) ((middle m).fst v a) ((west m).snd v b)
      · exact same_sign (P:=(middle m).measure) (Q:=(center m).measure) (a:=a) (b:=b)
          h ((middle m).b.star v) ((middle m).snd v a) ((center m).snd v b)
  · rfl
  · rcases y with ((⟨⟩|j)|j)
    · exact pass33 W P z h v
    · rfl
    · cases j
      · exact pass31 W P z h v
      · exact pass32 W P z h v

variable [Fintype H]

/-- Combined synchronous strategy including the optional fourth prompt. -/
def resource : Synchronous (Row H (Labels K) ⊕ Col H) (Pair m) :=
  entangled (fun z => (Sum.elim (row W P) (column P) z).measure)

/-- Nonzero mirrored correlation implies overlap of the selected prompt projections. -/
theorem support {x : Row H (Labels K)} {y : Col H}
    (h : (resource W P).corr (.inl x) (.inr y) a b ≠ 0) : Overlap W P x y a b :=
  bell_support (x:=Sum.inl x) (y:=Sum.inr y) (a:=a) (b:=b)
    (fun z => (Sum.elim (row W P) (column P) z).measure) h

end

end

end

end MIPStar.GapFormal.Square
