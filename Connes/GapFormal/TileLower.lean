import Connes.GapFormal.TileDraw

/-! costfree.tex. The two character words and the seven step signs (sec:freegame). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Tile
open Signal (Draw)
open Incidence Incidence.Design
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {F V A B : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform

variable (D : Design F V) (P : Pairing F V)

section
variable (L : A → V × V) (R : B → V × V)

section

/-- Character word induced by a vector through the pairing. -/
def code (x : V) : Character V := ⟨P.twist.bit x,P.twist.right x⟩

/-- Each role reads just two full field words, even on the merged prompts. -/
def grid : Grid Label V V A B :=
  ⟨fun a => code P (L a).1,fun a => code P (L a).2,
    fun a => code P (L a).1,fun a => code P (L a).2,
    fun _ a => code P (L a).1,fun _ a => code P (L a).2,
    fun b => code P (R b).1,fun b => code P (R b).1,
    fun b => code P (R b).2,fun b => code P (R b).2,
    fun b => code P (R b).1,fun b => code P (R b).2⟩

/-- All comparison bits determined by one mask tape. -/
def mask (z : Tape F V) : BridgePath.Mask A B :=
  (grid P L R).mask P.twist (left D P z) (right D P z)
    (fun a => P.twist.bit (L a).1 (s D z)) (fun a => P.twist.bit (L a).2 (s D z))

/-- Add the two vector components of an answer. -/
def fuse (x : V × V) := x.1+x.2
/-- Pull a column answer back along the plane for one label. -/
def col (i : Label) (b : B) := (D.plane P i).joint (R b)
/-- Add the plane offset to the pulled-back column answer. -/
def last (i : Label) (b : B) := (D.plane P i).offset + col D P R i b

omit [Fintype V] in
/-- Express the bottom left sign by the pulled-back column. -/
lemma sign31 (z : Tape F V) (b : B) :
    (mask D P L R z).g' b = P.twist.bit (col D P R (t D z) b) (s D z) := by
  unfold col
  conv_rhs => rw [show R b = ((R b).1,(R b).2) from rfl,(D.plane P _).combined]
  rfl

omit [Fintype V] in
/-- Express the bottom middle sign by the same pullback. -/
lemma sign32 (z : Tape F V) (b : B) :
    (mask D P L R z).h' b = P.twist.bit (col D P R (t D z) b) (s D z) :=
  sign31 D P L R z b

/-- Express the bottom right sign using the offset. -/
lemma sign33 (z : Tape F V) (b : B) :
    (mask D P L R z).i' b = P.twist.bit (last D P R (t D z) b) (s D z) := by
  rw [last,P.addL,(D.plane P _).offset_bit,← sign31 D P L R z b]
  rfl

end

/-! costincidence.tex. Cancel the other endpoint before changing the second mask law (sec:incidence). -/
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

section

omit [Field F] [Fintype F] [CharP F 2] [AddCommGroup V] [Module F V] [Fintype V] in
/-- Cancel the opposite endpoint using its unitary action. -/
lemma cancel (m : BridgePath.Mask A B) :
    S.endpoint v m = chord (((1 : Op ι) ⊗ₖ obs S.col1 m.a') *ᵥ v)
      (BridgePath.joint S.row2 S.col2 m.d (fun b => m.twist ^^ m.d' b) *ᵥ
        ((obs S.row1 m.a ⊗ₖ (1 : Op κ)) *ᵥ v)) := by
  have h := kron_unit (obs_unit S.row2 m.d) (obs_unit S.col2 (fun _ => m.twist))
  rw [Board.endpoint,chord_symm,← chord_unit h]
  have e : sgn m.twist * sgn m.twist = 1 := by cases m.twist <;> norm_num [sgn]
  simp only [mulVec_mulVec,Board.start,Board.finish,BridgePath.joint,← mul_kronecker_mul,
    obs_square,Matrix.one_mul,Matrix.mul_one,obs_twist,obs_const,Matrix.smul_mul,
    smul_smul,e,one_smul]

variable (G : Grid Label V V A B)

/-- Squared endpoint distance with two specified masks. -/
def cost (x y : V) := S.endpoint v (G.cube P.twist x y) ^ 2

/-- Replace the first mask by a uniform vector conditional on the second. -/
lemma change_u (j : Index) (a : Fˣ) (w : V) :
    11/27 * (U V).E (fun x => cost P S v G x w) ≤
      (D.left P j a).E (fun x => cost P S v G x w) := by
  simp only [cost,Board.untwist]
  exact compare_chord
    (((1 : Op ι) ⊗ₖ obs S.col2 (fun b => (G.d' b).bit w)) *ᵥ v)
    ((obs S.row2 (fun a => (G.d a).bit w) ⊗ₖ (1 : Op κ)) *ᵥ v)
    S.row1 S.col1 (D.left P j a).w unif (fun x a => (G.a a).bit x)
    (fun x b => P.twist.bit x w ^^ (G.a' b).bit x) (11/27)
    (fun r b => D.first_change P j a _
      ((G.a r).add.xor ((P.twist.left w).xor (G.a' b).add)))

/-- Replace the second mask after averaging the first uniformly. -/
lemma change_w (x : V) :
    57/100 * (U V).E (cost P S v G x) ≤ D.right.E (cost P S v G x) := by
  change 57/100 * (U V).E (fun y => cost P S v G x y) ≤
    D.right.E (fun y => cost P S v G x y)
  simp only [cost,cancel]
  exact compare_chord
    (((1 : Op ι) ⊗ₖ obs S.col1 (fun b => (G.a' b).bit x)) *ᵥ v)
    ((obs S.row1 (fun a => (G.a a).bit x) ⊗ₖ (1 : Op κ)) *ᵥ v)
    S.row2 S.col2 D.right.w unif (fun y a => (G.d a).bit y)
    (fun y b => P.twist.bit x y ^^ (G.d' b).bit y) (57/100)
    (fun r b => D.second_change P _
      ((G.d r).add.xor ((P.twist.right x).xor (G.d' b).add)))

end

/-! Restore two independent uniform masks in the right order (sec:incidence). -/

/-- Product of the two retained mask fractions. -/
def retained : ℝ := 11/27*(57/100)

/-- Compare the independent uniform cost with the actual two-mask law. -/
theorem two (G : Grid Label V V A B) :
    retained*S.cubeMean G P.twist v unif ≤
      law.E (fun z => cost P S v G (left D P z) (right D P z)) := by
  let f := cost P S v G
  have a : 57/100*S.cubeMean G P.twist v unif ≤
      D.right.E (fun y => (U V).E (fun x => f x y)) := by
    change 57/100*(U V).E (fun y => (U V).E (fun x => f x y)) ≤ _
    rw [Draw.flip,Draw.flip D.right,← Draw.scale]
    exact Draw.mono _ fun x => change_w D P S v G x
  rw [retained,mul_assoc,sample]
  refine (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 11/27)).trans ?_
  simp only [Design.right,Draw.bind_E,Draw.map_E]
  rw [← Draw.scale]
  refine Draw.mono _ fun j => ?_
  rw [← Draw.scale]
  exact Draw.mono _ fun a => change_u D P S v G j a (D.w j a.val)

/-- Recover the uniform root mean square bound from the path endpoints. -/
lemma restore :
    Real.sqrt retained * Real.sqrt (S.cubeMean (grid P L R) P.twist v unif) ≤
      rms law.w (fun z => S.endpoint v (mask D P L R z)) := by
  rw [← Real.sqrt_mul (by norm_num [retained] : 0 ≤ retained)]
  exact Real.sqrt_le_sqrt (two D P S v (grid P L R))

end

/-! costpacked.tex. Hidden scalar cost at fixed incident index and label (sec:packed). -/
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)

section

/-- Reject unequal vector summaries. -/
def disagree (f : A → V) (g : B → V) (a : A) (b : B) := decide (f a ≠ g b)

/-- Joint law of the hidden nonzero multiplier and private complement. -/
def blind := (U Fˣ).product (U V)

/-- Sample the hidden plane argument conditional on index and position. -/
def zed (j : Index) (i : Diag) (y : Fˣ × V) := D.point j i y.1.val y.2

omit [Fintype A] [Fintype B] in
/-- Bound the conditional sign error by the vector disagreement price. -/
lemma cap (j : Index) (i : Diag) (T : V →ₗ[F] V) (f : A → V) (g : B → V) :
    SignBound blind.w
      (fun y a => P.twist.bit (f a) (T (zed D j i y)))
      (fun y b => P.twist.bit (g b) (T (zed D j i y))) (disagree f g) price := by
  intro a b
  by_cases k : f a = g b
  · simp [k,disagree]
  have u := D.dispute P j i _
    (((P.twist.right (f a)).comp T.toAddMonoidHom).xor
      ((P.twist.right (g b)).comp T.toAddMonoidHom))
  rw [if_pos (show disagree f g a b = true by simp [disagree,k])]
  let m (y : Fˣ × V) := P.twist.bit (f a) (T (zed D j i y)) ^^
    P.twist.bit (g b) (T (zed D j i y))
  refine le_trans (b:=blind.E fun y => flag (m y)) ?_ ?_
  · refine le_of_eq (sum_congr rfl fun y _ => ?_)
    change (if m y then blind.w y else 0) = blind.w y * flag (m y)
    cases m y <;> simp [flag]
  · rw [blind,Draw.product_E]
    exact u

/-- Apply the sign estimate to the physical answer measurements. -/
lemma fixed (j : Index) (i : Diag) (T : V →ₗ[F] V) (f : A → V) (g : B → V)
    (M : Projectors A ι) (N : Projectors B κ) :
    blind.E (fun y => (Board.term v (BridgePath.joint M N
      (fun a => P.twist.bit (f a) (T (zed D j i y)))
      (fun b => P.twist.bit (g b) (T (zed D j i y)))))^2)
      ≤ 4*price*event v M N (disagree f g) := by
  simp only [Board.term,BridgePath.joint,sign_cost,Draw.scale]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (average_sign v M N (cap D P j i T f g)) (by norm_num)

end

/-! Integrating the hidden disagreement for a visible word (sec:packed). -/

/-- Squared sign discrepancy of a pair of masked readings. -/
def term (T : Label → V →ₗ[F] V) (f : Label → A → V) (g : Label → B → V)
    (M : Label → Projectors A ι) (N : Projectors B κ) (z : Tape F V) :=
  Board.term v (BridgePath.joint (M (t D z)) N
      (fun a => P.twist.bit (f (t D z) a) (T (t D z) (s D z)))
      (fun b => P.twist.bit (g (t D z) b) (T (t D z) (s D z))))

/-- Average the conditional estimate under the actual tape law. -/
lemma rate (T : Label → V →ₗ[F] V) (f : Label → A → V) (g : Label → B → V)
    (M : Label → Projectors A ι) (N : Projectors B κ) :
    law.E (fun z => term D P v T f g M N z ^ 2) ≤
    4*price*(U Index).E (fun j => (U Diag).E fun i =>
      event v (M (D.label j i)) N (disagree (f (D.label j i)) (g (D.label j i)))) := by
  rw [integrate,← Draw.scale]
  refine Draw.mono _ fun j => ?_
  rw [← Draw.scale]
  refine Draw.mono _ fun i => ?_
  have h := fixed D P v j i (T (D.label j i)) (f (D.label j i))
    (g (D.label j i)) (M (D.label j i)) N
  rw [blind,Draw.product_E] at h
  exact h

/-- Squared price for an ordinary fixed measurement. -/
def p₁ := 4*price
/-- Squared price with the bottom row density allowance. -/
def p₃ := 4*price*factor

/-- Bound root mean sign error using an ordinary cell discrepancy. -/
lemma ordinary (T : Label → V →ₗ[F] V) (f : A → V) (g : B → V)
    (M : Projectors A ι) (N : Projectors B κ) :
    rms law.w (term D P v T (fun _ => f) (fun _ => g) (fun _ => M) N) ≤
      Real.sqrt p₁ * Real.sqrt (event v M N (disagree f g)) := by
  rw [← Real.sqrt_mul (by norm_num [p₁,price] : 0 ≤ p₁)]
  apply Real.sqrt_le_sqrt
  simpa only [Draw.const] using rate D P v T (fun _ => f) (fun _ => g) (fun _ => M) N

/-- Pay for bottom row sign error under a uniform visible label. -/
lemma bottom (f : A → V) (g : Label → B → V) (M : Label → Projectors A ι)
    (N : Projectors B κ) :
    rms law.w (term D P v (fun _ => LinearMap.id) (fun _ => f) g M N) ≤
    Real.sqrt p₃ * Real.sqrt ((U Label).E
      (fun i => event v (M i) N (disagree f (g i)))) := by
  rw [← Real.sqrt_mul (by norm_num [p₃,price,factor] : 0 ≤ p₃)]
  apply Real.sqrt_le_sqrt
  refine (rate D P v (fun _ => LinearMap.id) (fun _ => f) g M N).trans ?_
  rw [p₃,mul_assoc (4*price)]
  exact mul_le_mul_of_nonneg_left (density _ (fun i => event_nn v (M i) N
    (disagree f (g i))) D.chart) (by norm_num [price])

end

/-! Four ordinary cells in the square path (sec:packed). -/
variable (L : A → V × V) (R : B → V × V)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype A] [Fintype B] (S : Board Label A B ι κ) (v : ι × κ → ℂ)
open BridgeJoin (event event_nn event_le)
open Real

/-- Disagreement event in the first row and second column. -/
def e12 := event v S.row1 S.col2
  (disagree (fun a => (L a).2) (fun b => (R b).1))

/-- Pay for the path step through the first row and second column. -/
lemma step12 :
    rms law.w (fun z => Board.term v (S.op12 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e12 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).u) (fun a => (L a).2)
    (fun b => (R b).1) S.row1 S.col2
  exact h

/-- Disagreement event in the first row and third column. -/
def e13 := event v S.row1 S.col3
  (disagree (fun a => fuse (L a)) (fun b => (R b).1))

/-- Pay for the path step through the first row and third column. -/
lemma step13 :
    rms law.w (fun z => Board.term v (S.op13 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e13 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).u) (fun a => fuse (L a))
    (fun b => (R b).1) S.row1 S.col3
  unfold term at h
  simp only [fuse,P.addL] at h
  exact h

/-- Disagreement event in the second row and third column. -/
def e23 := event v S.row2 S.col3
  (disagree (fun a => fuse (L a)) (fun b => (R b).2))

/-- Pay for the path step through the second row and third column. -/
lemma step23 :
    rms law.w (fun z => Board.term v (S.op23 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e23 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).w) (fun a => fuse (L a))
    (fun b => (R b).2) S.row2 S.col3
  unfold term at h
  simp only [fuse,P.addL] at h
  exact h

/-- Disagreement event in the second row and first column. -/
def e21 := event v S.row2 S.col1
  (disagree (fun a => (L a).1) (fun b => (R b).2))

/-- Pay for the path step through the second row and first column. -/
lemma step21 :
    rms law.w (fun z => Board.term v (S.op21 (mask D P L R z))) ≤
      sqrt p₁ * sqrt (e21 L R S v) := by
  have h := ordinary D P v (fun i => (D.plane P i).w) (fun a => (L a).1)
    (fun b => (R b).2) S.row2 S.col1
  exact h

/-! The three bottom cells (sec:packed). -/

/-- Mean bottom middle disagreement over visible labels. -/
def e32 := (U Label).E fun i => event v (S.row3 i) S.col2
  (disagree (fun a => (L a).2) (col D P R i))

/-- Bound the bottom middle sign change. -/
lemma step32 :
    rms law.w (fun z => Board.term v (S.op32 (t D z) (mask D P L R z))) ≤
      sqrt p₃ * sqrt (e32 D P L R S v) := by
  have h := bottom D P v (fun a => (L a).2) (col D P R) S.row3 S.col2
  simp only [Board.op32,show ∀ z, (mask D P L R z).h' = _ from
    fun z => funext (sign32 D P L R z)]
  exact h

/-- Mean bottom left disagreement over visible labels. -/
def e31 := (U Label).E fun i => event v (S.row3 i) S.col1
  (disagree (fun a => (L a).1) (col D P R i))

/-- Bound the bottom left sign change. -/
lemma step31 :
    rms law.w (fun z => Board.term v (S.op31 (t D z) (mask D P L R z))) ≤
      sqrt p₃ * sqrt (e31 D P L R S v) := by
  have h := bottom D P v (fun a => (L a).1) (col D P R) S.row3 S.col1
  simp only [Board.op31,show ∀ z, (mask D P L R z).g' = _ from
    fun z => funext (sign31 D P L R z)]
  exact h

/-- Mean bottom right disagreement with the plane offset. -/
def e33 := (U Label).E fun i => event v (S.row3 i) S.col3
  (disagree (fun a => fuse (L a)) (last D P R i))

/-- Bound the bottom right sign change. -/
lemma step33 :
    rms law.w (fun z => Board.term v (S.op33 (t D z) (mask D P L R z))) ≤
      sqrt p₃ * sqrt (e33 D P L R S v) := by
  have h := bottom D P v (fun a => fuse (L a)) (last D P R) S.row3 S.col3
  simp only [Board.op33,show ∀ z, (mask D P L R z).i' = _ from
    fun z => funext (sign33 D P L R z)]
  unfold term at h
  simp only [fuse,P.addL] at h
  exact h

end MIPStar.GapFormal.ScalePrice.Tile
