import Connes.GapFormal.FolioDirect

/-! costfree.tex. Restricted characters on the last row (sec:freegame). -/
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
variable (S : Plane p)
variable {a b : V × V}

omit [Fintype V] [DecidableEq V] in
/-- Evaluate the character of a joint pullback along a plane. -/
lemma along (k : V) (b : V × V) : p.twist.bit k (S.joint b) =
    (p.twist.bit (S.u k) b.1 ^^ p.twist.bit (S.w k) b.2) := by
  rw [p.symmetric,S.combined,p.symmetric b.1,p.symmetric b.2]

/-- The first bottom outcome matches the pulled-back first column. -/
lemma pass31 (h : (bottom p S).measure.E a * (west p).measure.E b ≠ 0) :
    a.1 = S.joint b := by
  refine distinguish p fun k => ?_
  have w := (west p).both (S.u k) (S.w k) b
  rw [joinG] at w
  rw [along]
  exact same_sign (P:=(bottom p S).measure) (Q:=(west p).measure) (a:=a) (b:=b)
    h ((bottom p S).a.star k) ((bottom p S).fst k a) w

/-- The second bottom outcome matches the pulled-back second column. -/
lemma pass32 (h : (bottom p S).measure.E a * (center p).measure.E b ≠ 0) :
    a.2 = S.joint b := by
  refine distinguish p fun k => ?_
  have w := (center p).both (S.u k) (S.w k) b
  rw [joinH] at w
  rw [along]
  exact same_sign (P:=(bottom p S).measure) (Q:=(center p).measure) (a:=a) (b:=b)
    h ((bottom p S).b.star k) ((bottom p S).snd k a) w

/-- The bottom sum includes the offset in its last-column agreement. -/
lemma pass33 (h : (bottom p S).measure.E a * (east p).measure.E b ≠ 0) :
    Tile.fuse a = S.offset + S.joint b := by
  refine distinguish p fun k => ?_
  rw [Tile.fuse,p.twist.right,p.twist.right,along,p.symmetric k S.offset,S.offset_bit]
  have h₀ : ((bottom p S).a.M k * (bottom p S).b.M k)ᴴ =
      (bottom p S).a.M k * (bottom p S).b.M k := (bottom p S).joint.star (k,k)
  refine same_sign (P:=(bottom p S).measure) (Q:=(east p).measure) (a:=a) (b:=b)
    h h₀ ((bottom p S).both k k a) ?_
  rw [twist,Matrix.smul_mul,(east p).both,smul_smul]
  simp only [sgn_xor]

end

/-! Reading a computational label of the first seed register (sec:freegame). -/
section
variable {Q W : Type} [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    (f : V → Q) (L : Q → V →ₗ[F] V)

section

/-- Diagonal projection onto one readout of the first register. -/
def band (q : Q) : Op (V × V) :=
  diagonal (fun i => if f i.1 = q then 1 else 0)

omit [AddCommGroup V] [Fintype V] [Fintype Q] in
/-- A computational readout projector is Hermitian. -/
lemma band_star (q : Q) : (band f q)ᴴ = band f q := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases k : f i.1 = q <;> simp [band,k]
  simp [band,h,Ne.symm h]

omit [AddCommGroup V] [Fintype V] in
/-- The readout projectors sum to the identity. -/
lemma band_sum : ∑ q, band f q = 1 := by
  ext i j
  by_cases e : i = j
  · subst j
    simp [Matrix.sum_apply,band]
  simp [Matrix.sum_apply,band,e]

omit [AddCommGroup V] [Fintype Q] in
/-- Each readout projector is idempotent. -/
lemma band_sq (q : Q) : band f q * band f q = band f q := by
  rw [band,diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [AddCommGroup V] [Fintype Q] [Fintype W] in
/-- A coarser readout fixes the corresponding finer projector. -/
lemma band_restrict (g : Q → W) (q : Q) :
    band (fun s => g (f s)) (g q) * band f q = band f q := by
  rw [band,band,diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases e : f i.1 = q <;> simp [e]

omit [AddCommGroup V] [Fintype Q] in
/-- Distinct readout projectors have zero product. -/
lemma band_zero {q q' : Q} (h : q ≠ q') :
    band f q * band f q' = 0 := by
  ext i j
  rw [band,band,diagonal_mul,diagonal_apply]
  by_cases e : f i.1 = q <;> simp [e,h]

end

/-! Controlled translation characters of a stable fiber (sec:freegame). -/
section

/-- Require translations selected by a reported value to preserve that value. -/
def Stable := ∀ s k, f (s + L (f s) k) = f s
/-- First-register translation by a specified vector. -/
def x (t : V) := weyl p 0 (t,0)
/-- First-register phase observable at a specified frequency. -/
def z (t : V) := weyl p (t,0) 0

/-- Additive family of translations along a linear map. -/
def groupX (t : V →ₗ[F] V) : Action V (V × V) :=
  translations p 0 (oneReg.comp t.toAddMonoidHom) (fun _ _ => (pairing p).zero_left _)

/-- Spectral measurement of the translations at the selected value. -/
def spectrum (q : Q) := (groupX p (L q)).measure p.twist p.injective

include p in
omit [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] in
/-- A stable translation preserves membership in the entire fiber. -/
lemma invariant (h : Stable f L) (q : Q) (k s : V) :
    f (s + L q k) = q ↔ f s = q := by
  constructor
  · intro a
    have w := h (s+L q k) k
    rw [a,add_assoc,p.twist.two p.injective,add_zero] at w
    exact w
  intro a
  exact (congrArg (fun o => f (s + L o k)) a.symm).trans ((h s k).trans a)

omit [Fintype Q] in
/-- The selected readout commutes with translations along its fiber. -/
lemma preserve (h : Stable f L) (q : Q) (k : V) :
    Commute (band f q) (x p (L q k)) := by
  show band f q * x p (L q k) = x p (L q k) * band f q
  ext i j
  rw [band,diagonal_mul,mul_diagonal,x,weyl,of_apply]
  by_cases a : i + (L q k,0) = j
  · subst j
    simp only [Prod.fst_add,invariant p f L h,ite_mul,zero_mul,mul_ite,mul_zero,
      mul_one,one_mul,if_true]
  simp [a]

omit [Fintype Q] in
/-- The readout commutes with all corresponding spectral projections. -/
lemma preserve_e (h : Stable f L) (q : Q) (u : V) :
    Commute (band f q) ((spectrum p L q).E u) := by
  change band f q * (groupX p (L q)).E p.twist u = (groupX p (L q)).E p.twist u * band f q
  rw [Action.E,Matrix.sum_mul,Matrix.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (_ • ·) (preserve p f L h q k).eq

end

/-! Measuring a computational word and a stable translation character (sec:freegame). -/
section
variable (h : Stable f L)

omit [Fintype Q] in
/-- A commuting product of readout and spectral projectors is idempotent. -/
lemma cut_sq (q : Q) (u : V) (a : Stable f L) :
    let R := band f q * (spectrum p L q).E u
    R * R = R := by
  dsimp only
  rw [Matrix.mul_assoc,← Matrix.mul_assoc ((spectrum p L q).E u),
    ← (preserve_e p f L a q u).eq,Matrix.mul_assoc,(spectrum p L q).proj,
    ← Matrix.mul_assoc,band_sq]

/-- The question controls the translation subspace. -/
def controlled (h : Stable f L) : Projectors (Q × V) (V × V) where
  E a := band f a.1 * (spectrum p L a.1).E a.2
  pos a := by
    have g := (posSemidef_conjTranspose_mul_self
      (band f a.1 * (spectrum p L a.1).E a.2)).nonneg
    rw [conjTranspose_mul,proj_star,band_star,← (preserve_e p f L h a.1 a.2).eq,
      cut_sq p f L _ _ h] at g
    exact g
  sum := by simp only [Fintype.sum_prod_type,← Matrix.mul_sum,Projectors.sum,
    Matrix.mul_one,band_sum]
  proj a := cut_sq p f L a.1 a.2 h

/-- A controlled outcome is supported on its stated computational value. -/
lemma selected (a : Q × V) :
    band f a.1 * (controlled p f L h).E a = (controlled p f L h).E a := by
  simp only [controlled,← Matrix.mul_assoc,band_sq]

/-- A controlled outcome has the selected translation character. -/
lemma sign_x (a : Q × V) (k : V) :
    x p (L a.1 k) * (controlled p f L h).E a =
    sgn (p.twist.bit k a.2) • (controlled p f L h).E a := by
  have e : x p (L a.1 k) * (spectrum p L a.1).E a.2 =
      sgn (p.twist.bit k a.2) • (spectrum p L a.1).E a.2 :=
    (groupX p (L a.1)).eigen p.twist k a.2
  simp only [controlled]
  rw [← Matrix.mul_assoc,← (preserve p f L h a.1 k).eq,Matrix.mul_assoc,e,Matrix.mul_smul]

end

/-! Reading the first register on overlapping projections (sec:freegame). -/

omit [AddCommGroup V] [Fintype Q] in
/-- Overlapping readout bands force equality of the two values. -/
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

/-- Nonzero overlap of projections is symmetric. -/
lemma reflected {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    {M : Projectors A ι} {N : Projectors B ι} {a : A} {b : B}
    (h : M.E a * N.E b ≠ 0) : N.E b * M.E a ≠ 0 := by
  intro e
  apply h
  simpa only [conjTranspose_mul,proj_star,conjTranspose_zero] using
    congrArg Matrix.conjTranspose e

/-- Compute the phase action on one matrix entry. -/
lemma z_entry (E : Op (V × V)) (k : V) (i j : V × V) :
    (z p k * E) i j = sgn (p.twist.bit k i.1) • E i j := by
  simp only [z,weyl,Matrix.mul_apply,of_apply,add_zero,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true,Complex.real_smul,pairing,p.twist.zero_left,
    Bool.xor_false]

omit [Fintype Q] in
/-- A known first-register character fixes the corresponding readout band. -/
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

end

/-! The joint and reference measurements and their question fields (sec:freegame). -/
open Sampler (Plan scheme)

variable {Q : Type} [Fintype Q] [DecidableEq Q] (L : Plan F Q V)

/-- Coarse computational question and the character of its kernel. -/
def jointRead := controlled p L.ask L.kern L.stable

/-- Preceding questions and the full character of a single block. -/
def refRead (i : Fin 3) :=
  controlled p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s k => L.earlier s i k)

/-- Overlap with a seed measurement determines the joint question. -/
lemma read_joint {a : Q × V} {b : V × V} {P : Projectors (V × V) (V × V)}
    (h : (jointRead p L).E a * P.E b ≠ 0)
    (e : ∀ k, z p k * P.E b = sgn (p.twist.bit k b.1) • P.E b) :
    a.1 = L.ask b.1 :=
  overlap L.ask (M:=jointRead p L) (N:=P) (a:=a) (b:=b) h
    (selected p L.ask L.kern L.stable a) (read_seed p L.ask (P.E b) b.1 e)

/-- The first joint question agrees with the opposite data seed. -/
lemma dataA {a : Q × V} {b : V × V}
    (h : (jointRead p L).E a * (west p).measure.E b ≠ 0) :
    a.1 = L.ask b.1 :=
  read_joint p L (P:=(west p).measure) (a:=a) (b:=b) h (fun k => (west p).fst k b)

/-- The second joint question agrees with the opposite data seed. -/
lemma dataB {a : V × V} {b : Q × V}
    (h : (top p).measure.E a * (jointRead p L).E b ≠ 0) :
    b.1 = L.ask a.1 :=
  read_joint p L (P:=(top p).measure) (a:=b) (b:=a)
    (reflected (M:=(top p).measure) (N:=jointRead p L) (a:=a) (b:=b) h)
    (fun k => (top p).fst k a)

/-- Each earlier question agrees with its reference prefix. -/
lemma earlier {a b : Q × V} (i : Fin 3)
    (h : (jointRead p L).E a * (refRead p L i).E b ≠ 0) :
    L.head i a.1 = b.1 := by
  refine overlap (fun s => L.head i (L.ask s))
    (M:=jointRead p L) (N:=refRead p L i) (a:=a) (b:=b) h ?_
    (selected p _ _ _ b)
  have w : band L.ask a.1 * (jointRead p L).E a = (jointRead p L).E a :=
    selected p L.ask L.kern L.stable a
  conv_lhs => rhs; rw [← w]
  rw [← Matrix.mul_assoc,band_restrict,w]

/-! Agreement on all character comparisons (sec:freegame). -/

omit [Fintype V] in
/-- The translation observable is Hermitian in characteristic two. -/
lemma x_star (k : V) : (x p k)ᴴ = x p k :=
  weyl_star p _ _ ((pairing p).zero_left _)

/-- Overlapping joint and reference outcomes agree on the selected test. -/
lemma picked {a b : Q × V} (i : Fin 3)
    (h : (jointRead p L).E a * (refRead p L i).E b ≠ 0) :
    (scheme L p).test i a = (scheme L p).ref i b := by
  have t := earlier p L (a:=a) (b:=b) i h
  refine Prod.ext t ?_
  change p.pull (L.piece i) a.2 = p.pull (L.cut i b.1) b.2
  apply p.injective
  funext k
  rw [p.pulled,p.pulled,p.symmetric a.2,p.symmetric b.2]
  have g := sign_x p L.ask L.kern L.stable a (L.piece i k)
  rw [L.localize,t] at g
  have r := sign_x p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s u => L.earlier s i u) b (L.cut i b.1 k)
  rw [L.subset] at r
  exact same_sign (P:=jointRead p L) (Q:=refRead p L i) (a:=a) (b:=b)
    h (x_star p _) g r

/-- Full block masks are projections, as for the three disjoint fields. -/
def Blocks := ∀ i k, L.piece i (L.piece i k) = L.piece i k

/-- Overlapping full and reference readings agree on the corresponding block. -/
lemma full (u : Blocks L) {a : V × V} {b : Q × V} (i : Fin 3) {M : Projectors (V × V) (V × V)}
    (h : M.E a * (refRead p L i).E b ≠ 0)
    (w : ∀ k, x p k * M.E a = sgn (p.twist.bit k a.2) • M.E a) :
    (scheme L p).block i a.2 = (scheme L p).block i b.2 := by
  change p.pull (L.piece i) a.2 = p.pull (L.piece i) b.2
  apply p.injective
  funext k
  rw [p.pulled,p.pulled,p.symmetric a.2,p.symmetric b.2]
  have r := sign_x p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s u => L.earlier s i u) b (L.piece i k)
  rw [u i k] at r
  exact same_sign (P:=M) (Q:=refRead p L i) (a:=a) (b:=b)
    h (x_star p _) (w (L.piece i k)) r

end MIPStar.GapFormal.ScalePrice.Bell
