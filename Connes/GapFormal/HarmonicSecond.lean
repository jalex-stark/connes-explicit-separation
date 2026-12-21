import Connes.GapFormal.HarmonicSide

/-! costblock.tex. Integration of end energies (sec:flow). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

namespace Harmonic
open Fee Bill Flow BridgeLift Ramp
open scoped Matrix.Norms.L2Operator
open Block

variable {X Y : Op ι} (a : 0 ≤ X) (b : 0 ≤ Y) (Q : Scheme)
variable {H E D : Op ι} (h : 0 ≤ H) (e : Orth E) (d : Orth D)

section
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

variable (k : ∀ j, Rule Q h (T j))

include k

/-- The average lost mass is twice the integrated discarded block cost. -/
lemma border_eq : 2*Q.avg (border Q h p T) = avglost p T H := by
  unfold border
  simp only [Grid.draw,Grid.sum,symmetric,frontCost]
  congr 1
  refine p.cong fun j => p.cong fun l => sum_congr rfl fun i _ => ?_
  exact norm_moment _ Q ((k l).piece i) _

/-- Control the integrated missed cost by half the lost mass. -/
theorem side_cap : 2*Q.avg (side Q h p T) ≤ avglost p T H := by
  rw [← border_eq Q h p T k]
  exact mul_le_mul_of_nonneg_left (Grid.mono _ (side_le Q h p T)) (by norm_num)

/-- Control integrated local mismatch by the lost mass. -/
theorem gap_cap' : Q.avg (gapCost Q h p T) ≤ avglost p T H := by
  rw [← border_eq Q h p T k,← Grid.mul]
  exact Grid.mono _ (gap_le Q h p T)

end

/-! costblock.tex eq:blockaux. The two ends and the matching rectangle. -/
section
variable (P R : Projectors F ι)

include a b e d in
/-- Split a difference of compressed images into matching and discarded blocks. -/
lemma rect_eq (p : E*X = X*E) (q : D*Y = Y*D) :
    sqF (X*E-Y*D) = sqF (X*(E*D)-(E*D)*Y) +
      (sqF (X*E*(1-D)) + sqF (Y*D*(1-E))) := by
  have c : sqF (E*D*Y) = sqF (Y*D*E) := by
    rw [← adj,conjTranspose_mul,conjTranspose_mul,e.star,d.star,
      b.posSemidef.isHermitian.eq,Matrix.mul_assoc]
  rw [diff,diff,c,cross_dot a e d p q,dot,(Block.part_pos a e p).posSemidef.isHermitian.eq,
    ← Matrix.mul_assoc X E D]
  linarith only [split_r d (X*E),split_r e (Y*D)]

/-- Integrated cost of the matching block. -/
def same (E D : Op ι) :=
  Q.avg (fun u => sqF (image a Q u*(E*D)-(E*D)*image b Q u))

/-- Integrated distance between two images at the same label. -/
def pairCost (i : F) := Q.avg (fun u => sqF (slice Q h P i u-slice Q h R i u))

/-- The label distance is the matching cost plus the two end costs. -/
lemma pair_eq (p : Rule Q h P) (r : Rule Q h R) (i : F) :
    pairCost Q h P R i =
      same (pinch_pos P h) (pinch_pos R h) Q (P.E i) (R.E i) + ends H (P.E i) (R.E i) := by
  have w (u : ℝ) := rect_eq (sample_pos Q h P u) (sample_pos Q h R u) (orth P i)
    (orth R i) (sample_comm Q h P i u) (sample_comm Q h R i u)
  simp only [pairCost,slice_eq,w,Grid.add]
  simp only [← slice_eq,slice,norm_moment _ Q (p.piece i),norm_moment _ Q (r.piece i)]
  rfl

end

/-! Pair formula for D₁ and the separate variation estimate (sec:flow). -/
section
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

/-- Express twice the integrated label variance by two independent prompts. -/
lemma pair_stack :
    2*Q.avg (stackVar Q h p T) =
      p.E fun j => p.E fun l => ∑ i, pairCost Q h (T j) (T l) i := by
  unfold stackVar
  rw [← Grid.mul]
  simp only [Finset.mul_sum,← two_draws,Grid.sum,Grid.draw,Draw.sum,pairCost]

/-- Bound the distance at each label by its original change cost with the embedding factor. -/
lemma pair_cap (P R : Projectors F ι) (k : Rule Q h P) (w : Rule Q h R)
    (l : Link (pinch_pos P h) (pinch_pos R h) Q) (i : F) :
    pairCost Q h P R i ≤ 4*delta H (P.E i) (R.E i) := by
  rw [pair_eq Q h P R k w]
  have g := lipschitz _ _ Q l (P.E i*R.E i)
  rw [← Matrix.mul_assoc,pinch_right,Matrix.mul_assoc (P.E i) (R.E i),pinch_left,
    ← Matrix.mul_assoc (P.E i) _ (R.E i),← Matrix.mul_assoc (P.E i)] at g
  unfold same
  have v := match_total h (orth P i) (orth R i)
  unfold matchOp at v
  have a : 0 ≤ ends H (P.E i) (R.E i) := add_nonneg (sqF_nn _) (sqF_nn _)
  linarith only [g,v,a]

/-- Control integrated conditional variation by twice the original change. -/
lemma scatter_cap (k : ∀ j, Rule Q h (T j))
    (r : ∀ j l, Link (pinch_pos (T j) h) (pinch_pos (T l) h) Q) :
    Q.avg (scatter Q h p T) ≤ 2*avgfull p T H := by
  refine (Grid.mono Q.toGrid (scatter_le Q h p T)).trans ?_
  have e := p.mono fun j => p.mono fun l =>
    sum_le_sum (s:=univ) fun i _ => pair_cap Q h (T j) (T l) (k j) (k l) (r j l) i
  rw [← pair_stack] at e
  simp only [← Finset.mul_sum,Draw.scale] at e
  unfold avgfull Block.full
  linarith only [e]

end

/-! Splitting matrix space into range and kernel. -/
section

omit [DecidableEq ι]
/-- Linear map compressing a matrix on both sides. -/
def clip (M : Op ι) : Op ι →ₗ[ℝ] Op ι where
  toFun X := M*X*M
  map_add' _ _ := by simp only [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by simp only [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]

/-- Evaluate the compression map. -/
lemma clip_apply (M X : Op ι) : clip M X = M*X*M := rfl

/-- The real matrix inner product is additive in its first argument. -/
lemma dot_addL (X Y Z : Op ι) : dot (X+Y) Z = dot X Z + dot Y Z := by
  rw [dot,dot,dot,conjTranspose_add,Matrix.add_mul,tr_add]

/-- The real matrix inner product is additive in its second argument. -/
lemma dot_addR (X Y Z : Op ι) : dot X (Y+Z) = dot X Y + dot X Z := by
  rw [dot,dot,dot,Matrix.mul_add,tr_add]

/-- Expand a difference in the first argument. -/
lemma dot_subL (X Y Z : Op ι) : dot (X-Y) Z = dot X Z - dot Y Z := by
  rw [dot,dot,dot,conjTranspose_sub,Matrix.sub_mul,tr_sub]

/-- Expand a difference in the second argument. -/
lemma dot_subR (X Y Z : Op ι) : dot X (Y-Z) = dot X Y - dot X Z := by
  rw [dot,dot,dot,Matrix.mul_sub,tr_sub]

/-- Hermitian compression is symmetric for the matrix inner product. -/
lemma clip_dot {M : Op ι} (m : Mᴴ = M) (X Y : Op ι) :
    dot (clip M X) Y = dot X (clip M Y) := by
  rw [dot,dot,clip_apply,clip_apply,conjTranspose_mul,conjTranspose_mul,m]
  simp only [Matrix.mul_assoc]
  rw [rotate M]
  simp only [Matrix.mul_assoc]

/-- Decompose into range and kernel for a symmetric linear map. -/
theorem split_space (R : Op ι →ₗ[ℝ] Op ι)
    (s : ∀ X Y, dot (R X) Y = dot X (R Y)) (B : Op ι) :
    ∃ X Y, R Y = 0 ∧ B = R X + Y := by
  have t : LinearMap.range R ⊔ LinearMap.ker R = ⊤ := by
    apply Submodule.eq_top_of_disjoint _ _ R.finrank_range_add_finrank_ker.ge
    rw [Submodule.disjoint_def]
    rintro Z ⟨X,rfl⟩ e
    apply Optimize.frobenius_zero
    rw [sqF,s,LinearMap.mem_ker.mp e]
    simp [dot,tr]
  have j : B ∈ LinearMap.range R ⊔ LinearMap.ker R := by rw [t]; trivial
  obtain ⟨_,⟨X,rfl⟩,Y,r,g⟩ := Submodule.mem_sup.mp j
  exact ⟨X,Y,LinearMap.mem_ker.mp r,g.symm⟩

end

/-! I−S′ and its restrictions. -/
section

/-- Complement of the squared difference of two projectors. -/
def keepOp (E D : Op ι) := 1-(E-D)^2

/-- The complementary operator is symmetric in the projectors. -/
lemma keep_flip (E D : Op ι) : keepOp E D = keepOp D E := by
  rw [keepOp,keepOp,← neg_sub E D,pow_two,pow_two,neg_mul_neg]

include e in
omit [DecidableEq ι] in
/-- An orthogonal projector is positive. -/
lemma ortho_pos : 0 ≤ E := (gram_nn E).trans_eq (by rw [e.star,e.sq])

include e d

/-- Resolve the squared difference into two complementary compressions. -/
lemma split_square :
    (E-D)^2 = E*(1-D)*E + (1-E)*D*(1-E) := by
  simp only [pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,e.sq,d.sq,
    Matrix.mul_assoc]
  abel

/-- The complementary operator is positive. -/
lemma keep_pos : 0 ≤ keepOp E D := by
  have m : keepOp E D = E*D*E + (1-E)*(1-D)*(1-E) := by
    rw [keepOp,split_square e d]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,e.sq]
    abel
  rw [m]
  exact add_nonneg (self_nn (ortho_pos d) e.star)
    (self_nn (ortho_pos (orth_complement d)) (orth_complement e).star)

/-- The complementary operator is at most the identity. -/
lemma keep_le : keepOp E D ≤ 1 :=
  sub_le_self _ (sq_pos (by rw [conjTranspose_sub,e.star,d.star]))

/-- Restrict the complement on the right by the first projector. -/
lemma keep_left : keepOp E D * E = E*D*E := by
  simp only [keepOp,pow_two,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,e.sq,d.sq,
    Matrix.mul_assoc]
  abel

/-- Restrict the complement on the left by the first projector. -/
lemma keep_right : E * keepOp E D = E*D*E := by
  have g := congrArg Matrix.conjTranspose (keep_left e d)
  simpa only [conjTranspose_mul,e.star,d.star,(keep_pos e d).posSemidef.isHermitian.eq,
    Matrix.mul_assoc] using g

end

/-! Common null space of the two compressions. -/
section
variable (U V : Op ι)

include e in
omit [DecidableEq ι] in
/-- Compressing twice by the same projector has no further effect. -/
lemma clip_id : clip E (clip E U) = clip E U := by
  simp only [clip_apply,← Matrix.mul_assoc,e.sq]
  rw [Matrix.mul_assoc _ E E,e.sq]

include e in
omit [DecidableEq ι] in
/-- Pairing with a projection compression gives the squared compressed norm. -/
lemma clip_norm : dot U (clip E U) = sqF (clip E U) := by
  rw [sqF,clip_dot e.star,clip_id e]

include e d

omit [DecidableEq ι] in
/-- Split a matrix into the sum of the two compressions and a common kernel term. -/
lemma decompose :
    ∃ V Z, clip E Z = 0 ∧ clip D Z = 0 ∧ U = (clip E V + clip D V) + Z := by
  have r (X Y : Op ι) :
      dot ((clip E+clip D) X) Y = dot X ((clip E+clip D) Y) := by
    simp only [LinearMap.add_apply,dot_addL,dot_addR,clip_dot e.star,clip_dot d.star]
  obtain ⟨V,Z,g,k⟩ := split_space _ r U
  have c := congrArg (dot Z) g
  simp only [LinearMap.add_apply,dot_addR,clip_norm e,clip_norm d] at c
  rw [show dot Z 0 = 0 by simp [dot,tr]] at c
  refine ⟨V,Z,Optimize.frobenius_zero _ ?_,Optimize.frobenius_zero _ ?_,k⟩
  all_goals linarith only [c,sqF_nn (clip E Z),sqF_nn (clip D Z)]

/-- Compute complementary compression on the range of the first compression. -/
lemma on_range : clip (keepOp E D) (clip E U) = clip E (clip D (clip E U)) := by
  simp only [clip_apply]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,keep_left e d,Matrix.mul_assoc _ E (keepOp E D),
    keep_right e d]
  simp only [Matrix.mul_assoc]

end

/-! The excess vanishes on either compression range. -/
section

/-- Subtract the complementary compression and squared compression difference from identity. -/
def excess (E D : Op ι) : Op ι →ₗ[ℝ] Op ι :=
  LinearMap.id - clip (keepOp E D) - (clip E-clip D).comp (clip E-clip D)

/-- Evaluate the residual map on an individual matrix. -/
lemma excess_eq (U : Op ι) :
    excess E D U = U - clip (keepOp E D) U -
      (clip E (clip E U - clip D U) - clip D (clip E U - clip D U)) := rfl

include e d
variable (U V : Op ι)

/-- The residual map kills the first compression range. -/
lemma kills_left : excess E D (clip E U) = 0 := by
  rw [excess_eq,on_range e d,clip_id e,map_sub,map_sub,clip_id e,clip_id d]
  abel

/-- The residual map kills the second compression range. -/
lemma kills_right : excess E D (clip D U) = 0 := by
  rw [excess_eq,keep_flip,on_range d e,clip_id d,map_sub,map_sub,clip_id e,clip_id d]
  abel

/-- Write the residual pairing in terms of the two compression differences. -/
lemma excess_dot :
    dot U (excess E D V) = dot U V - dot U (clip (keepOp E D) V) -
      dot (clip E U - clip D U) (clip E V - clip D V) := by
  simp only [excess_eq,dot_subL,clip_dot e.star,clip_dot d.star,dot_subR,map_sub]
  abel

/-- The residual linear map is symmetric. -/
lemma excess_sym :
    dot (excess E D U) V = dot U (excess E D V) := by
  rw [dot_sym,excess_dot e d,excess_dot e d,dot_sym V U,dot_sym V,
    clip_dot (keep_pos e d).posSemidef.isHermitian.eq,dot_sym (clip E V-clip D V)]

end

/-! Positivity tested on arbitrary matrices. -/
section
variable (U : Op ι)

/-- The pairing of a matrix with its contractive compression is at most its squared norm. -/
lemma clip_contract {V : Op ι} (p : 0 ≤ V) (r : V ≤ 1) :
    dot U (clip V U) ≤ sqF U := by
  have v := p.posSemidef.isHermitian.eq
  have c := (sq_contr p r).trans r
  rw [pow_two] at c
  have k : sqF (clip V U) ≤ sqF U :=
    (HS.right (show V*Vᴴ ≤ 1 by rw [v]; exact c) (V*U)).trans
      (HS.left (show Vᴴ*V ≤ 1 by rw [v]; exact c) U)
  have g := sqF_nn (U-clip V U)
  rw [diff] at g
  linarith only [g,k]

include e d

/-- The residual quadratic form is nonnegative. -/
theorem excess_nonneg : 0 ≤ dot U (excess E D U) := by
  obtain ⟨V,Z,p,q,r⟩ := decompose e d U
  rw [r,map_add,map_add,kills_left e d,kills_right e d,zero_add,zero_add,
    dot_addL,← excess_sym e d,map_add,kills_left e d,kills_right e d,zero_add,
    show dot (0 : Op ι) (Z) = 0 by simp [dot,tr],zero_add,excess_dot e d,p,q,sub_self]
  rw [show dot (0 : Op ι) 0 = 0 by simp [dot,tr],sub_zero]
  exact sub_nonneg.mpr (clip_contract Z (keep_pos e d) (keep_le e d))

/-- Bound the difference of the two compressions retaining the complementary pairing. -/
theorem clip_bound :
    sqF (E*U*E-D*U*D) ≤ sqF U - dot U (keepOp E D*U*keepOp E D) := by
  have k := excess_nonneg e d U
  rw [excess_dot e d] at k
  exact sub_nonneg.mp k

end

/-! First inequality, including the subtracted trace. -/
section

/-- Mass left after paying for the matching difference and both ends. -/
def spare (H E D : Op ι) := 2*delta H E D - ends H E D - sqF (matchOp H E D)
/-- Trace cost of the squared projector difference on both sides. -/
def squareCharge (H E D : Op ι) := tr (H*(E-D)^2*H*(E-D)^2)

include e in
omit [DecidableEq ι] in
/-- An outcome compression is supported by the projector on both sides. -/
lemma supports (U : Op ι) :
    E*(E*U*E) = E*U*E ∧ (E*U*E)*E = E*U*E := by
  constructor
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e.sq]
  · rw [Matrix.mul_assoc _ E E,e.sq]

include h e d

/-- Split the compressed difference into its matching block and ends. -/
lemma ends_match :
    sqF (E*H*E-D*H*D) = sqF (matchOp H E D) + ends H E D := by
  obtain ⟨i,j⟩ := supports e H
  obtain ⟨k,l⟩ := supports d H
  have r := rect_eq (self_nn h e.star) (self_nn h d.star) e d
    (i.trans j.symm) (k.trans l.symm)
  rw [j,l,← Matrix.mul_assoc _ E D,j,Matrix.mul_assoc E D _,k] at r
  simpa only [ends,Block.front,matchOp,Matrix.mul_assoc] using r

/-- Compute the mass minus the complementary pairing using the square trace cost. -/
lemma trace_compl :
    sqF H - dot H (keepOp E D*H*keepOp E D) =
      2*delta H E D - squareCharge H E D := by
  have s := h.posSemidef.isHermitian.eq
  rw [sq_trace h,dot,s,delta,square_mean s (by rw [conjTranspose_sub,e.star,d.star])]
  unfold keepOp squareCharge
  generalize (E-D)^2 = J
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,tr_sub,pow_two H]
  rw [rotate H (J*H),← Matrix.mul_assoc H H J,rotate (H*H)]
  simp only [Matrix.mul_assoc]
  ring

/-- The spare mass pays for the full square trace cost. -/
theorem aux : squareCharge H E D ≤ spare H E D := by
  have g := clip_bound e d H
  rw [ends_match h e d,trace_compl h e d] at g
  unfold spare
  linarith only [g]

end

/-! Moment of the double compression. -/
section
variable (P R : Projectors F ι)

include h e d in
/-- Bound a double compression onto the missed outcome by the trace cost. -/
lemma corner :
    sqF ((1-D)*(E*H*E)*(1-D)) ≤ squareCharge H E D := by
  have a := self_nn (ortho_pos (orth_complement d)) e.star
  have w : E*(1-D)*E ≤ (E-D)^2 := by
    rw [split_square e d]
    exact le_add_of_nonneg_right (self_nn (ortho_pos d) (orth_complement e).star)
  rw [norm_compress (orth_complement d) (self_nn h e.star).posSemidef.isHermitian.eq,
    (orth_complement d).star,squareCharge]
  refine le_trans (le_of_eq ?_) ((retained a w h.posSemidef.isHermitian.eq).trans_eq ?_)
  · simp only [← Matrix.mul_assoc]
    rw [rotate _ E]
    simp only [Matrix.mul_assoc]
  · rw [rotate _ H]
    simp only [Matrix.mul_assoc]

/-- The trace cost is invariant under exchanging the two projectors. -/
lemma square_flip (H E D : Op ι) : squareCharge H E D = squareCharge H D E := by
  unfold squareCharge
  simp only [← neg_sub E D,pow_two,neg_mul_neg]

/-- Charge the integrated missed corner to the trace cost at the original label. -/
lemma corner_cost (k : Rule Q h R) (i : F) :
    Q.avg (fun u => sqF ((1-P.E i)*slice Q h R i u*(1-P.E i))) ≤
      spare H (P.E i) (R.E i) := by
  refine (compress_bound _ Q (k.piece i) (orth_complement (orth P i))).trans ?_
  exact (corner h (orth R i) (orth P i)).trans
    ((square_flip H _ _).le.trans (aux h (orth P i) (orth R i)))

end

/-! The centered directional difference on the missed block (sec:flow). -/
open Real

variable (p : Draw A) (T : A → Projectors F ι)
local notation "M₀" => (Leakage.avg p T)

section

include e in
/-- Control both off-support sides of a Hermitian matrix retaining the corner. -/
lemma double_side (s : Xᴴ = X) :
    2*sqF (X*(1-E)) ≤ sqF X + sqF ((1-E)*X*(1-E)) := by
  have g := split_l e (X*(1-E))
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc] at g
  have v := proj_right (orth_complement e) (E*X)
  rw [← adj (E*X),conjTranspose_mul,e.star,s] at v
  linarith only [g,v,split_r e X]

include e in
/-- Apply the two-sided bound relative to a supported comparison matrix. -/
lemma shifted (s : Xᴴ = X) (t : Yᴴ = Y) (u : X*E = X) :
    2*sqF (Y*(1-E)) ≤ sqF (X-Y) + sqF ((1-E)*Y*(1-E)) := by
  have g := double_side e (X:=X-Y) (by rw [conjTranspose_sub,s,t])
  have r : X*(1-E) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,u,sub_self]
  rw [Matrix.mul_assoc (1-E),Matrix.sub_mul,r,zero_sub,Block.neg_sq,Matrix.mul_neg,Block.neg_sq,
    ← Matrix.mul_assoc] at g
  exact g

/-- Control each missed label mean by its variation and missed corner. -/
lemma shifted_at (j : A) (i : F) (u : ℝ) :
    2*sqF (kept Q h p T u i*(1-(T j).E i)) ≤
      sqF (slice Q h (T j) i u - kept Q h p T u i) +
      p.E fun l => sqF ((1-(T j).E i)*slice Q h (T l) i u*(1-(T j).E i)) := by
  have v : slice Q h (T j) i u * (T j).E i = slice Q h (T j) i u := by
    rw [slice_eq,Matrix.mul_assoc,(T j).proj]
  refine (shifted (orth (T j) i) (slice_pos Q h (T j) i u).posSemidef.isHermitian.eq
    (kept_nn Q h p T u i).posSemidef.isHermitian.eq v).trans (add_le_add le_rfl ?_)
  rw [kept,← m_left,← m_right]
  exact sub_nonneg.mp (mpos p _)

end

/-! The second bound on R₁ (sec:flow). -/

/-- Average the spare mass over two independent prompts and all labels. -/
def reserve (H : Op ι) := p.E fun j => p.E fun l =>
  ∑ i, spare H ((T j).E i) ((T l).E i)

/-- Mean squared mass in the doubly missed corners. -/
def corners (u : ℝ) := p.E fun j => p.E fun l =>
  ∑ i, sqF ((1-(T j).E i)*slice Q h (T l) i u*(1-(T j).E i))

/-- Bound twice the missed cost by the label variance and corner terms. -/
lemma both_at (u : ℝ) : 2*side Q h p T u ≤ stackVar Q h p T u + corners Q h p T u := by
  have v := p.mono fun j =>
    sum_le_sum (s:=univ) fun i _ => shifted_at Q h p T j i u
  rw [side,miss_eq p T _ (fun i => (kept_nn Q h p T u i).posSemidef.isHermitian.eq)]
  simp only [Draw.sum,Draw.scale,sum_add_distrib,← Finset.mul_sum,Draw.add] at v
  simp only [Draw.sum,stackVar,corners,← Block.centered]
  exact v

/-- Use spare mass to pay for the integrated corner terms. -/
theorem side_second (k : ∀ j, Rule Q h (T j)) :
    2*Q.avg (side Q h p T) ≤ Q.avg (stackVar Q h p T) + reserve p T H := by
  have v := Grid.mono Q.toGrid (both_at Q h p T)
  rw [Grid.mul,Grid.add] at v
  refine v.trans (add_le_add le_rfl ?_)
  unfold corners reserve
  simp only [Grid.draw,Grid.sum]
  exact p.mono fun j => p.mono fun l => sum_le_sum fun i _ =>
    corner_cost Q h (T j) (T l) (k l) i

end Harmonic
end Grove
end MIPStar.GapFormal.ScalePrice
