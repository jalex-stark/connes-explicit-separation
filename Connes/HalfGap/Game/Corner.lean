import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.CurveCount
import Connes.HalfGap.Game.CurveMinors
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Lemmas.CutoffPenalty
import Connes.HalfGap.Lemmas.Samples

/-! Prepend the index zero and expand the determinant at its first row. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Matrix
variable {n : ℕ}

lemma corner (M N : Matrix (Fin (n+1)) (Fin (n+1)) F) (t : F)
    (e : N 0 0 = M 0 0 + t) (row : ∀ i : Fin n, N 0 i.succ = M 0 i.succ)
    (rest : ∀ (i : Fin n) j, N i.succ j = M i.succ j) :
    N.det = M.det + t*(M.submatrix Fin.succ Fin.succ).det := by
  have h (j : Fin (n+1)) : N.submatrix Fin.succ j.succAbove = M.submatrix Fin.succ j.succAbove := by
    ext i k
    exact rest i _
  rw [det_succ_row_zero N,det_succ_row_zero M,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [h]
  simp only [e,row,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero]
  ring

namespace Block
variable (l : Fin n ↪o Fin 17) (h : ∀ i, 2 ≤ (l i).val)

def ahead (h : ∀ i, 2 ≤ (l i).val) : Fin (n+1) ↪o Fin 17 :=
  OrderEmbedding.ofStrictMono (Fin.cons 0 (fun i => l i)) (by
    intro i j hlt
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hlt).elim
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Fin.cons_succ]
        have := h j
        omega
      | succ i =>
        simp only [Fin.cons_succ]
        exact l.strictMono (Fin.succ_lt_succ_iff.mp hlt))

lemma at_zero : ahead l h 0 = 0 := by simp [ahead]

lemma at_succ (i : Fin n) : ahead l h i.succ = l i := by simp [ahead]

lemma ahead_sep (g : Separated l) : Separated (ahead l h) := by
  intro i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp only [at_zero,at_succ,Fin.val_zero]
  · decide
  · rename_i j
    have := h j
    omega
  · omega
  · apply g
end Block
end MIPStar.GapFormal.HalfGap.Codes
end

/-! The slope of a minor with an extra leading row and column is the original minor. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]

namespace Block
variable {n : ℕ} (l : Fin n ↪o Fin 17) (h : Separated l)

lemma unchanged (x : Point F) (t : F) (i j : Fin n) (g : 0 < (l i).val ∨ 0 < (l j).val) :
    minor l h (x+t • direction 0) i j = minor l h x i j := by
  have a : (index l h i j).val ≠ 0 := by
    change i.val + shift l j ≠ 0
    intro z
    have p : i.val = 0 := by omega
    have q : shift l j = 0 := by omega
    have r : i = j := by
      by_contra w
      have := (increasing l h) (show i < j by omega)
      omega
    subst j
    have := diag l i
    omega
  simp [minor,direction,zero_pow a]

lemma fixed (b : ∀ i, 0 < (l i).val) (x : Point F) (t : F) :
    minor l h (x+t • direction 0) = minor l h x := by
  ext i j
  exact unchanged _ h x t i j (.inl (b i))
variable (b : ∀ i, 2 ≤ (l i).val)

omit [Field F] in
lemma tail_same (x : Point F) :
    (minor _ (ahead_sep l b h) x).submatrix Fin.succ Fin.succ = minor l h x := by
  ext i j
  change x (index _ _ _ _) = x (index _ _ _ _)
  congr 1
  apply Fin.ext
  simp only [index,shift,at_succ,Fin.val_succ]
  have : j.val+1 ≤ (l j).val := by
    have m : ∀ i : Fin n, 2 ≤ shift l i := by
      intro i
      have e := b ⟨0,Nat.zero_lt_of_lt i.isLt⟩
      have f := (increasing l h).monotone
        (show (⟨0,Nat.zero_lt_of_lt i.isLt⟩ : Fin n) ≤ i from Nat.zero_le _)
      unfold shift at f
      simp only [Nat.sub_zero] at f
      exact e.trans f
    have := m j
    unfold shift at this
    omega
  omega

theorem tilt (x : Point F) (t : F) :
    (minor _ (ahead_sep l b h) (x+t • direction 0)).det =
      (minor _ (ahead_sep l b h) x).det + t*(minor l h x).det := by
  nth_rw 1 [← tail_same l h b x]
  apply corner
  · simp [minor,diagonal,direction,at_zero]
  · intro i
    exact unchanged _ _ x t 0 i.succ (.inr (by rw [at_succ]; have := b i; omega))
  · intro i j
    exact unchanged _ _ x t i.succ j (.inl (by rw [at_succ]; have := b i; omega))
end Block
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Adding r selector indices recovers the tail columns at degree r. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Adjacent Polynomial

abbrev Level := Fin 5

abbrev Column (r : Level) := Words 16 (13-r.val)
variable {r : Level}

def extend (a : Column r) : Exponent :=
  ⟨Fin.cons 0 a.val,by
    rw [cut,Fin.cons_zero,Fin.tail_cons]
    exact ⟨by decide,fun i h => (a.property.1 i h).trans (Nat.sub_le _ _),a.property.2⟩⟩

lemma extend_inj : Function.Injective (extend (r:=r)) := by
  intro a b h
  apply Subtype.ext
  have e := congrArg (fun z : Exponent => Fin.tail z.val) h
  simpa only [extend,Fin.tail_cons] using e
variable (a : Column r) (k : Fin 13)

abbrev indices : Fin (Adjacent.layer (extend a) k).card ↪o Fin 17 :=
  (Adjacent.layer (extend a) k).orderEmbOfFin rfl

lemma above (i) : 0 < (indices a k i).val := by
  have e := (Adjacent.layer (extend a) k).orderEmbOfFin_mem rfl i
  by_contra! f
  have q : indices a k i = 0 := Fin.ext (by omega)
  change indices a k i ∈ Adjacent.layer (extend a) k at e
  rw [q] at e
  simp [Adjacent.layer,extend] at e

lemma enough (h : k.val < r.val) (i) : 2 ≤ (indices a k i).val := by
  have e := (Adjacent.layer (extend a) k).orderEmbOfFin_mem rfl i
  have p := above a k i
  by_contra! f
  have q : indices a k i = (0:Fin 16).succ := Fin.ext (by simp; omega)
  change indices a k i ∈ Adjacent.layer (extend a) k at e
  rw [q] at e
  have t := (mem_filter.mp e).2
  simp only [extend,Fin.cons_succ,Adjacent.rank,Fin.val_succ,Fin.val_zero] at t
  norm_num at t
  have := a.property.1 0 rfl
  omega

lemma invariant (x : Point F) (t : F) :
    label (extend a) (x+t • direction 0) = label (extend a) x := by
  apply prod_congr rfl
  intro j _
  unfold factor
  rw [Block.fixed _ _ (above a j)]

def promoted (x : Point F) : F :=
  if h : k.val < r.val then
    (Block.minor _ (Block.ahead_sep _ (enough a k h)
      (Block.of_sparse (sparse (extend a) k))) x).det
  else factor (extend a) k x

def grown (x : Point F) : F := ∏ j, promoted a j x

lemma aff (x y : F) : Highest 1 y (fun t => x+t*y) := by
  refine ⟨C x+C y*X,natDegree_add_le_of_degree_le ?_ ?_,by simp,
    fun t => by rw [eval_add,eval_C,eval_mul,eval_C,eval_X,mul_comm]⟩
  · simp
  · simpa using natDegree_C_mul_X_pow_le y 1

lemma slope (x : Point F) :
    Highest (if k.val < r.val then 1 else 0) (factor (extend a) k x)
      (fun t => promoted a k (x+t • direction 0)) := by
  unfold promoted
  by_cases b : k.val < r.val
  · simp only [if_pos b,dif_pos b,Block.tilt _ (Block.of_sparse (sparse (extend a) k))
      (enough a k b) x]
    exact aff (F:=F) _ _
  · simp only [if_neg b,dif_neg b,factor,Block.fixed _ _ (above a k)]
    exact Highest.const _

theorem slopes (x : Point F) :
    Highest r.val (label (extend a) x) (fun t => grown a (x+t • direction 0)) := by
  have p := Highest.prod univ (fun j => slope a j x)
  have h : (∑ j : Fin 13, if j.val < r.val then 1 else 0 : ℕ) = r.val := by
    clear p
    revert a
    fin_cases r <;> intro <;> decide
  rw [h] at p
  exact p

theorem admissible : Legal (grown a (F:=F)) := by
  intro z s
  have d (j) : Degree 1 (fun t => promoted a j (z+t • direction s)) := by
    by_cases b : j.val < r.val
    · simp only [promoted,dif_pos b]
      apply Block.degree
    · simp only [promoted,dif_neg b,factor]
      apply Block.degree
  choose p hp t using d
  refine ⟨∏ j, p j,?_,fun u => by simp only [eval_prod,t,grown]⟩
  exact (natDegree_prod_le ..).trans ((sum_le_sum (s:=univ) fun j _ => hp j).trans_eq (by simp))

end MIPStar.GapFormal.HalfGap.Codes
end

/-! Independent tail columns give compatible information sets at five levels. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Adjacent Matrix

abbrev Node := Fin 16 → Fin 14

def nodes (E : Fin 14 ↪ F) (i : Node) : Path F := fun j => E (i j)
variable [Fintype F]

def spot (s : Fin 17 ↪ F) (z : Path F) (t : F) : Point F :=
  chart s (Fin.cons t z)

lemma vary (s : Fin 17 ↪ F) (e : s 0 = 0) (z : Path F) (t : F) :
    spot s z t = spot s z 0 + t • direction 0 := by
  have w (u : F) : Function.update (Fin.cons 0 z : Point F) 0 u = Fin.cons u z := by
    funext j
    induction j using Fin.cases <;> simp
  unfold spot
  rw [← w t,patch,e,w]
variable (E : Fin 14 ↪ F) (s : Fin 17 ↪ F) (r : Level)

def testRows : Matrix Node (Column r) F :=
  Matrix.of fun i a => label (extend a) (spot s (nodes E i) 0)

theorem col_free (q : Fintype.card F = 2^18) (e : s 0 = 0) :
    LinearIndependent F (testRows E s r).col := by
  have h := (free E s q).comp (extend (r:=r)) extend_inj
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp h c
  ext i
  have a : chart s (grid E i) = spot s (nodes E (Fin.tail i)) (E (i 0)) := by
    unfold spot
    congr 1
    funext j
    induction j using Fin.cases <;> simp [nodes,grid,Fin.tail]
  have p := congrFun hc (Fin.tail i)
  simpa only [Function.comp_apply,Finset.sum_apply,Pi.smul_apply,Matrix.col,Matrix.transpose_apply,
    Pi.zero_apply,
    evaluations,testRows,Matrix.of_apply,a,vary s e _ (E (i 0)),invariant] using p

def liftCol {u r : Level} (h : r ≤ u) (a : Column u) : Column r :=
  ⟨a.val,fun i e => (a.property.1 i e).trans (Nat.sub_le_sub_left h _),a.property.2⟩

lemma expand {u r : Level} (h : r ≤ u) (t : Set Node)
    (b : LinearIndepOn F (testRows E s u).row t) :
    LinearIndepOn F (testRows E s r).row t :=
  enlarge _ _ (liftCol h) (fun _ _ => rfl) t b

structure Sites where
  row : Level → Set Node
  full : ∀ r, LinearIndepOn F (testRows E s r).row (row r)
  count : ∀ r, Fintype.card (row r) = Fintype.card (Column r)
  sub10 : row 1 ⊆ row 0
  sub32 : row 3 ⊆ row 2
  sub31 : row 3 ⊆ row 1

lemma chooseSites (q : Fintype.card F = 2^18) (e : s 0 = 0) :
    Nonempty (Sites E s) := by
  have mk (i : Level) := extend_rows _ (col_free E s i q e)
  obtain ⟨a,_,ha,ea⟩ := mk 4 ∅ (linearIndepOn_empty ..)
  obtain ⟨b,_,hb,eb⟩ := mk 3 ∅ (linearIndepOn_empty ..)
  obtain ⟨c,bc,hc,ec⟩ := mk 2 b (expand E s (by decide) b hb)
  obtain ⟨d,bd,hd,ed⟩ := mk 1 b (expand E s (by decide) b hb)
  obtain ⟨f,df,hf,ef⟩ := mk 0 d (expand E s (by decide) d hd)
  refine ⟨⟨![f,d,c,b,a],?_,?_,df,bc,bd⟩⟩
  · intro i; fin_cases i
    · exact hf
    · exact hd
    · exact hc
    · exact hb
    · exact ha
  · intro i; fin_cases i
    · exact ef
    · exact ed
    · exact ec
    · exact eb
    · exact ea
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Recover leading coefficients of corrections and leave earlier choices intact. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
open Polynomial Matrix
variable (E : Fin 14 ↪ F)

/-- The verifier reads only coefficients zero through four of a selector restriction. -/
def readout (f : F → F) (i : Level) : F :=
  ∑ b, f (E b)*dual E ⟨i.val,by omega⟩ b

lemma readout_add (f g : F → F) (i : Level) :
    readout E (fun t => f t+g t) i = readout E f i + readout E g i := by
  simp only [readout,add_mul,sum_add_distrib]

lemma readout_top {f : F → F} (i : Level) {x : F} (h : Highest i.val x f) :
    readout E f i = x := by
  obtain ⟨p,hp,m,e⟩ := h
  have hdeg : p.degree < ↑(#(univ : Finset (Fin 14))) := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < 14 by omega))
  have a := congrArg (fun q : F[X] => q.coeff i.val)
    (Lagrange.eq_interpolate E.injective.injOn hdeg)
  simpa only [Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul,m,e,readout,dual] using a.symm
variable [Fintype F] (s : Fin 17 ↪ F) (D : Sites E s)

def selectAt (f : Point F → F) (z : Path F) : Level → F :=
  readout E (fun t => f (spot s z t))

def Thin (f : Point F → F) : Prop :=
  Legal f ∧ ∀ z : Path F, Degree 4 (fun t => f (spot s z t))

lemma thin_add {f g : Point F → F} (h : Thin s f) (k : Thin s g) :
    Thin s (fun x => f x+g x) :=
  ⟨fun x d => (h.1 x d).add (k.1 x d),fun z => (h.2 z).add (k.2 z)⟩
variable (r : Level)

def delta (c : Column r → F) (x : Point F) : F := ∑ a, grown a x*c a

lemma delta_high (e : s 0 = 0) (c : Column r → F) (z : Path F) :
    Highest r.val (∑ a, label (extend a) (spot s z 0)*c a)
      (fun t => delta r c (spot s z t)) := by
  have h := Highest.sum (fun a => (slopes a (spot s z 0)).scale (c a))
  have w : (fun t => delta r c (spot s z t)) =
      (fun t => ∑ a, c a*grown a (spot s z 0+t • direction 0)) := by
    funext t
    rw [vary s e z t]
    simp only [delta,mul_comm]
  rw [w]
  simpa only [mul_comm] using h

lemma delta_thin (e : s 0 = 0) (c : Column r → F) : Thin s (delta r c) :=
  ⟨combine admissible c,fun z => (delta_high s r e c z).degree.mono (by omega)⟩

lemma delta_row (e : s 0 = 0) (c : Column r → F) (i : Node) :
    selectAt E s (delta r c) (nodes E i) r = (testRows E s r *ᵥ c) i :=
  readout_top E r (delta_high s r e c (nodes E i))

lemma delta_up (e : s 0 = 0) (c : Column r → F) (i : Node) (u : Level) (h : r < u) :
    selectAt E s (delta r c) (nodes E i) u = 0 :=
  readout_top E u ((delta_high s r e c (nodes E i)).raise h)
end MIPStar.GapFormal.HalfGap.Codes
end

/-! Successive corrections interpolate all 16,966,324,826,223,844 cells. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F : Type} [Field F]
variable [Fintype F] {E : Fin 14 ↪ F} {s : Fin 17 ↪ F}

namespace Sites
variable (D : Sites E s)

abbrev Cell := Σ r, D.row r

def entry (f : Point F → F) (i : D.Cell) :=
  selectAt E s f (nodes E i.2.val) i.1

def Fits (v : D.Cell → F) (k : ℕ) :=
  ∃ f, Thin s f ∧ ∀ (i : D.Cell), k ≤ i.1.val → D.entry f i = v i

theorem descend (e : s 0 = 0) (v : D.Cell → F) (r : Level) (w : D.Fits v (r.val+1)) :
    D.Fits v r.val := by
  obtain ⟨f,hf,a⟩ := w
  obtain ⟨c,k⟩ := solve_rows _ _ (D.full r) (fun i => v ⟨r,i⟩ - D.entry f ⟨r,i⟩)
  refine ⟨_,thin_add s hf (delta_thin s r e c),?_⟩
  rintro ⟨u,i⟩ (h : r.val ≤ u.val)
  change readout E (fun t => f (spot s (nodes E i.val) t) +
    delta r c (spot s (nodes E i.val) t)) u = _
  rw [readout_add]
  change D.entry f ⟨u,i⟩ + selectAt E s (delta r c) (nodes E i.val) u = _
  rcases h.eq_or_lt with z|z
  · have : r = u := Fin.ext z
    subst u
    have eq := congrFun k i
    dsimp only at eq
    rw [delta_row E s r e,eq]
    abel
  · rw [delta_up E s r e c i u z,add_zero]
    exact a _ z

theorem complete (e : s 0 = 0) (v : D.Cell → F) :
    ∃ f, Thin s f ∧ D.entry f = v := by
  have w : D.Fits v 5 :=
    ⟨fun _ => 0,⟨fun _ _ => Degree.const 13 0,fun _ => Degree.const 4 0⟩,
      fun i h => (Nat.not_le_of_lt i.1.isLt h).elim⟩
  have a := D.descend e v 4 w
  have b := D.descend e v 3 a
  have c := D.descend e v 2 b
  have d := D.descend e v 1 c
  obtain ⟨f,h,k⟩ := D.descend e v 0 d
  exact ⟨f,h,funext fun i => k i (Nat.zero_le _)⟩

abbrev Pair := D.row 1 ⊕ D.row 3

theorem counts :
    Fintype.card D.Cell = 16966324826223844 ∧
    Fintype.card D.Pair = 6826594914434973 ∧
    Fintype.card (D.row 3) = 3310229162762600 := by
  obtain ⟨e,f,g,h,i⟩ := Adjacent.counts
  have p : Fintype.card (D.row 0) = 3558080995487432 := (D.count 0).trans e
  have q : Fintype.card (D.row 1) = 3516365751672373 := (D.count 1).trans f
  have r : Fintype.card (D.row 2) = 3433424336855836 := (D.count 2).trans g
  have u : Fintype.card (D.row 3) = 3310229162762600 := (D.count 3).trans h
  have t : Fintype.card (D.row 4) = 3148224579445603 := (D.count 4).trans i
  refine ⟨?_,?_,u⟩
  · unfold Cell
    rw [Fintype.card_sigma]
    change (∑ j : Fin 5, Fintype.card (D.row j)) = _
    rw [Fin.sum_univ_five,p,q,r,u,t]
  · unfold Pair
    rw [Fintype.card_sum,q,u]

end Sites
end MIPStar.GapFormal.HalfGap.Codes
end
