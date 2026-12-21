import Connes.GapFormal.FolioAgree

/-! sec:packed. Padding the two kinds of spectral answer. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open Incidence (Pairing Plane Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open BridgeHybrid (group mismatch)

section
variable {A B ι : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

/-- Pad a square answer by a fixed extra value. -/
def sqr (b : B) (M : Projectors A ι) := group M (fun a => (a,b))
/-- Pad an additional answer by a fixed square value. -/
def extn (a : A) (N : Projectors B ι) := group N (fun b => (a,b))

/-- Evaluate each padded square outcome. -/
lemma sqr_eq (b : B) (M : Projectors A ι) (a : A × B) :
    (sqr b M).E a = if b = a.2 then M.E a.1 else 0 := by
  rcases a with ⟨u,v⟩
  by_cases e : b = v <;> simp [sqr,group,BridgeHybrid.part,e]

/-- Evaluate each padded additional outcome. -/
lemma extn_eq (a : A) (N : Projectors B ι) (b : A × B) :
    (extn a N).E b = if a = b.1 then N.E b.2 else 0 := by
  rcases b with ⟨u,v⟩
  by_cases e : a = u <;> simp [extn,group,BridgeHybrid.part,e]

omit [DecidableEq ι] in
/-- Remove the left padding condition from a nonzero product. -/
lemma omit_l {h : Prop} [Decidable h] {U₀ V₀ : Op ι}
    (e : (if h then U₀ else 0) * V₀ ≠ 0) : U₀ * V₀ ≠ 0 := by
  by_cases a : h <;> simp [a] at e ⊢
  exact e

omit [DecidableEq ι] in
/-- Remove the right padding condition from a nonzero product. -/
lemma omit_r {h : Prop} [Decidable h] {U₀ V₀ : Op ι}
    (e : U₀ * (if h then V₀ else 0) ≠ 0) : U₀ * V₀ ≠ 0 := by
  by_cases a : h <;> simp [a] at e ⊢
  exact e

end

/-! sec:packed. One fine answer space and the honest first-stage measurements. -/
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)

/-- Fine answer containing both square and auxiliary components. -/
abbrev Fine (Q V : Type) := (V × V) × Q × V
/-- Adjoin an old answer to the fine answer. -/
abbrev Answer (Q V I : Type) := Fine Q V × I

/-- Unused fields can be filled locally. The stored first character is also the seed in the data
prompt. -/
def face : Panel.Face Q V I C (Answer Q V I) (Answer Q V I) where
  scheme := Sampler.scheme L p
  ask := L.ask
  label a := a.1.2
  old a := a.2
  seed a := a.1.1.1
  answer a := a.2
  spin a := a.1.1.2
  twin a := a.1.2
  report := f

/-- Instantiate the packed free game with both adaptive samplers. -/
def free := Tableau.game (face p L f) (face p R g) G p

/-- Honest row measurement on the padded fine alphabet. -/
def row : AKey → Projectors (Fine Q V) (V × V)
  | .one => sqr (L.ask 0,0) (Bell.top p).measure
  | .two => sqr (L.ask 0,0) (Bell.middle p).measure
  | .three i => sqr (L.ask 0,0) (Bell.bottom p (G.plane p i)).measure
  | .ask => extn (0,0) (jointRead p L)
  | .mirror => extn (0,0) (jointRead p R)
  | .ref i => extn (0,0) (refRead p R i)

/-- Honest column measurement on the padded fine alphabet. -/
def column : BKey → Projectors (Fine Q V) (V × V)
  | .one => sqr (L.ask 0,0) (Bell.west p).measure
  | .two => sqr (L.ask 0,0) (Bell.center p).measure
  | .three _ => sqr (L.ask 0,0) (Bell.east p).measure
  | .ask => extn (0,0) (jointRead p R)
  | .mirror => extn (0,0) (jointRead p L)
  | .ref i => extn (0,0) (refRead p L i)

/-- Place both players' prompt measurements in one indexed family. -/
def list : AKey ⊕ BKey → Projectors (Fine Q V) (V × V) :=
  Sum.elim (row G p L R) (column p L R)

/-- Require a nonzero product of row and column outcome projectors. -/
def overlapAt (i : AKey) (j : BKey) (a b : Fine Q V) :=
  (row G p L R i).E a * (column p L R j).E b ≠ 0

/-! sec:packed. The seven square comparisons on padded answers. -/
section
variable {a b : Fine Q V} (m n : I)

section

/-- The two fine outcomes and old answers pass the chosen role test. -/
def OK (i : AKey) (j : BKey) (a b : Fine Q V) (m n : I) :=
  bad (face p L f) (face p R g) G p i j (a,m) (b,n) = false

/-- Equality makes the inequality indicator false. -/
lemma solid {D : Type} {x y : D} (e : x = y) :
    decide (x ≠ y) = false := decide_eq_false (not_not.mpr e)

/-- Overlapping first-cell outcomes agree on their common seed. -/
lemma seed (h : overlapAt G p L R .one .one a b) : a.1.1 = b.1.1 := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  exact pass11 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))

omit [Fintype I] [Fintype C] in
/-- Verify the first row and second column comparison. -/
lemma cell12 (h : overlapAt G p L R .one .two a b) :
    OK G p L R f g .one .two a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass12 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom middle comparison. -/
lemma cell32 (i : Label) (h : overlapAt G p L R (.three i) .two a b) :
    OK G p L R f g (.three i) .two a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass32 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom left comparison. -/
lemma cell31 (i : Label) (h : overlapAt G p L R (.three i) .one a b) :
    OK G p L R f g (.three i) .one a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass31 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom right comparison including the offset. -/
lemma cell33 (i : Label) (h : overlapAt G p L R (.three i) (.three ()) a b) :
    OK G p L R f g (.three i) (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass33 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the first row and last column comparison. -/
lemma cell13 (h : overlapAt G p L R .one (.three ()) a b) :
    OK G p L R f g .one (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass13 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the second row and last column comparison. -/
lemma cell23 (h : overlapAt G p L R .two (.three ()) a b) :
    OK G p L R f g .two (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass23 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the second row and first column comparison. -/
lemma cell21 (h : overlapAt G p L R .two .one a b) :
    OK G p L R f g .two .one a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := Bell.pass21 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

end

/-! sec:packed. Joint, mirror, reference, and full-block cells. -/

/-- Equal readouts have no mismatch. -/
lemma match_eq {D : Type} [DecidableEq D] {c d : D} (e : c = d) : mismatch c d = false :=
  decide_eq_false (not_not.mpr e)

omit [Fintype I] [Fintype C] in
/-- Verify Alice's joint question against Bob's mirror. -/
lemma mirrorA (h : overlapAt G p L R .ask .mirror a b) :
    OK G p L R f g .ask .mirror a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  have t : a.2 = b.2 := by
    by_contra e
    exact omit_r (omit_l h) (proj_orthogonal _ _ _ e)
  exact match_eq t

omit [Fintype I] [Fintype C] in
/-- Verify Bob's joint question against Alice's mirror. -/
lemma mirrorB (h : overlapAt G p L R .mirror .ask a b) :
    OK G p L R f g .mirror .ask a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  have t : a.2 = b.2 := by
    by_contra e
    exact omit_r (omit_l h) (proj_orthogonal _ _ _ e)
  exact match_eq t.symm

omit [Fintype I] [Fintype C] in
/-- Verify Alice's restricted reading against Bob's reference. -/
lemma refA (i : Fin 3) (h : overlapAt G p L R .ask (.ref i) a b) :
    OK G p L R f g .ask (.ref i) a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  exact match_eq (Bell.picked p L (a:=a.2) (b:=b.2) i (omit_r (omit_l h)))

omit [Fintype I] [Fintype C] in
/-- Verify Bob's restricted reading against Alice's reference. -/
lemma refB (i : Fin 3) (h : overlapAt G p L R (.ref i) .ask a b) :
    OK G p L R f g (.ref i) .ask a b m n := by
  rw [overlapAt,row,column,extn_eq,extn_eq] at h
  have q := reflected (M:=refRead p R i) (N:=jointRead p R) (a:=a.2) (b:=b.2)
    (omit_r (omit_l h))
  exact match_eq (Bell.picked p R (a:=b.2) (b:=a.2) i q)

omit [Fintype I] [Fintype C] in
/-- Verify Alice's full block against Bob's reference. -/
lemma blockA (u : Blocks L) (i : Fin 3) (h : overlapAt G p L R .two (.ref i) a b) :
    OK G p L R f g .two (.ref i) a b m n := by
  rw [overlapAt,row,column,sqr_eq,extn_eq] at h
  exact match_eq (Bell.full p L u (a:=a.1) (b:=b.2) i (M:=(Bell.middle p).measure)
    (omit_r (omit_l h)) (fun k => (Bell.middle p).snd k a.1))

omit [Fintype I] [Fintype C] in
/-- Verify Bob's full block against Alice's reference. -/
lemma blockB (u : Blocks R) (i : Fin 3) (h : overlapAt G p L R (.ref i) .two a b) :
    OK G p L R f g (.ref i) .two a b m n := by
  rw [overlapAt,row,column,extn_eq,sqr_eq] at h
  have q := reflected (M:=refRead p R i) (N:=(Bell.center p).measure) (a:=a.2) (b:=b.1)
    (omit_r (omit_l h))
  exact match_eq (Bell.full p R u (a:=b.1) (b:=a.2) i (M:=(Bell.center p).measure)
    q (fun k => (Bell.center p).snd k b.1))

end

/-! sec:packed. Using the old synchronous list in either order. -/
section
variable {Z D : Type} [Fintype D] (S : Synchronous Z D) (l r : Q → Z) (u w : Q → D → I)
    {a b : Fine Q V} {m n : D}

section

/-- Require supported old outcomes to give equal summaries under the sampled questions. -/
def Accurate :=
  ∀ s i j, S.corr (l (L.ask s)) (r (R.ask s)) i j ≠ 0 →
    f s (u (L.ask s) i) = g s (w (R.ask s) j)

/-- Data prompts use the other old player. Joint prompts use the local old player. -/
def choose {H U₀ : Type} (l r : Q → U₀) : Role H → Fine Q V → U₀
  | .one, a => r (R.ask a.1.1)
  | _, a => l a.2.1

/-- Acceptance after selecting the local old responses from the fine outcomes. -/
def pass (i : AKey) (j : BKey) (a b : Fine Q V) (m n : D) :=
  OK G p L R f g i j a b (choose R u w i a m) (choose L w u j b n)

omit [Fintype I] [Fintype C] in
/-- Verify the left joint measurement against the right data. -/
lemma dataLeft (h : overlapAt G p L R .ask .one a b)
    (q : S.corr (l a.2.1) (l (L.ask b.1.1)) m n ≠ 0) :
    pass G p L R f g u w .ask .one a b m n := by
  rw [overlapAt,row,column,extn_eq,sqr_eq] at h
  have t := Bell.dataA p L (a:=a.2) (b:=b.1) (omit_r (omit_l h))
  rw [t] at q
  have e := S.agree _ _ _ q
  change mismatch (a.2.1,u a.2.1 m) (L.ask b.1.1,u (L.ask b.1.1) n) = false
  rw [t,e]
  exact match_eq rfl

omit [Fintype I] [Fintype C] in
/-- Verify the right joint measurement against the left data. -/
lemma dataRight (h : overlapAt G p L R .one .ask a b)
    (q : S.corr (r (R.ask a.1.1)) (r b.2.1) m n ≠ 0) :
    pass G p L R f g u w .one .ask a b m n := by
  rw [overlapAt,row,column,sqr_eq,extn_eq] at h
  have t := Bell.dataB p R (a:=a.1) (b:=b.2) (omit_r (omit_l h))
  rw [t] at q
  have e := S.agree _ _ _ q
  change mismatch (b.2.1,w b.2.1 n) (R.ask a.1.1,w (R.ask a.1.1) m) = false
  rw [t,e]
  exact match_eq rfl

omit [Fintype I] [Fintype C] in
/-- Verify both old summaries and the common seed together. -/
lemma dataBoth (good : Accurate L R f g S l r u w) (h : overlapAt G p L R .one .one a b)
    (q : S.corr (r (R.ask a.1.1)) (l (L.ask b.1.1)) m n ≠ 0) :
    pass G p L R f g u w .one .one a b m n := by
  have t := seed G p L R h
  rw [t,S.symmetric] at q
  change mismatch (a.1.1,g a.1.1 (w (R.ask a.1.1) m))
    (b.1.1,f b.1.1 (u (L.ask b.1.1) n)) = false
  rw [t,good _ _ _ q]
  exact match_eq rfl

end

/-! sec:packed. Perfect support for every prompt pair. -/
section

omit [Fintype I] [Fintype C] in
/-- Supported outcomes pass every ordered pair of prompt roles (sec:packed). -/
theorem all_pairs (bl : Blocks L) (br : Blocks R) (good : Accurate L R f g S l r u w)
    (i : AKey) (j : BKey) (h : overlapAt G p L R i j a b)
    (q : S.corr (choose R l r i a) (choose L r l j b) m n ≠ 0) :
    pass G p L R f g u w i j a b m n := by
  cases i <;> cases j
  · exact dataBoth G p L R f g S l r u w good h q
  · unfold pass
    exact cell12 G p L R f g _ _ h
  · unfold pass
    exact cell13 G p L R f g _ _ h
  · exact dataRight G p L R f g S r u w h q
  · rfl
  · rfl
  · unfold pass
    exact cell21 G p L R f g _ _ h
  · rfl
  · unfold pass
    exact cell23 G p L R f g _ _ h
  · rfl
  · rfl
  · rename_i t
    unfold pass
    exact blockA G p L R f g _ _ bl t h
  · rename_i t
    unfold pass
    exact cell31 G p L R f g _ _ t h
  · rename_i t
    unfold pass
    exact cell32 G p L R f g _ _ t h
  · rename_i t _y
    unfold pass
    exact cell33 G p L R f g _ _ t h
  · rfl
  · rfl
  · rfl
  · exact dataLeft G p L R f g S l u w h q
  · rfl
  · rfl
  · rfl
  · unfold pass
    exact mirrorA G p L R f g _ _ h
  · rename_i t
    unfold pass
    exact refA G p L R f g _ _ t h
  · rfl
  · rfl
  · rfl
  · unfold pass
    exact mirrorB G p L R f g _ _ h
  · rfl
  · rfl
  · rfl
  · rename_i t
    unfold pass
    exact blockB G p L R f g _ _ br t h
  · rfl
  · rename_i t
    unfold pass
    exact refB G p L R f g _ _ t h
  · rfl
  · rfl

end

/-! sec:packed. Coupling two seed registers to old synchronous play. -/

/-- Couple the entangled fine measurements to the old synchronous correlations. -/
def control := (Square.entangled (list G p L R)).control S id
  (Sum.elim (choose R l r) (choose L r l))

omit [Fintype I] [Fintype C] in
/-- Construct commuting witness data from the supported old summaries. -/
theorem perfect (bl : Blocks L) (br : Blocks R) (good : Accurate L R f g S l r u w) :
    Mirrors (free G p L R f g).V := by
  refine ⟨_,_,_,control G p L R S l r,fun x => .inl x.1,fun y => .inr y.1,
    fun x a => (a.1,choose R u w x.1 a.1 a.2),
    fun y b => (b.1,choose L w u y.1 b.1 b.2),?_⟩
  intro x y a b h
  have q := mul_ne_zero_iff.mp h
  have t : overlapAt G p L R x.1 y.1 a.1 b.1 :=
    Square.bell_support (list G p L R) (x:=.inl x.1) (y:=.inr y.1)
      (a:=a.1) (b:=b.1) q.1
  exact congrArg Bool.not
    (all_pairs G p L R f g S l r u w (a:=a.1) (b:=b.1) (m:=a.2) (n:=b.2)
      bl br good x.1 y.1 t q.2)

omit [Fintype I] [Fintype C] in
/-- Use the old mirrored verifier to obtain the new commuting witness. -/
theorem mirrored (bl : Blocks L) (br : Blocks R) (old : Q → Q → I → I → Bool)
    (hm : Mirrors old) (a : ∀ s i j, old (L.ask s) (R.ask s) i j = true → f s i = g s j) :
    Mirrors (free G p L R f g).V := by
  obtain ⟨Z,D,hD,S,l,r,u,w,h⟩ := hm
  exact perfect G p L R f g S l r u w bl br (fun s i j t => a s _ _ (h _ _ i j t))

end

/-! sec:packed. Transfer from the actual old distribution to the free-game gap. -/
open Passage (Prior)
open Signal (Draw)

variable (old : Game Q Q I I) {δ : ℝ}

/-- The actual old question law is generated by the coupled seed. -/
def Law := ∀ h : Q → Q → ℝ,
  avg old h = (Draw.uniform V).E (fun s => h (L.ask s) (R.ask s))

/-- Both endpoints compute the old comparison using their own reported seed. -/
def Reads := ∀ s a b, old.V (L.ask s) (R.ask s) a b = true ↔ f s a = g s b

omit [Fintype F] [CharP F 2] [DecidableEq V] [DecidableEq Q] [DecidableEq I] [Fintype C] in
/-- Transfer the old game gap to the sampled comparison of summaries. -/
lemma loss (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-δ) : Prior L.ask R.ask f g δ := by
  intro ι κ _ _ _ _ v M N
  have h := common_loss old ht hq M N v
  rw [GapFormal.loss,law] at h
  refine h.trans_eq (Draw.cong _ fun s => ?_)
  have t : BridgeJoin.reject old (L.ask s) (R.ask s) = Passage.loses f g s := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    have t := test s a b
    simp [BridgeJoin.reject,Passage.loses,mismatch,← t]
  rw [t]

variable [Nonempty I] [Nonempty Q]

/-- Deduce the finite-dimensional loss of the independent question game. -/
theorem finite (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-δ) (hδ : δ ≤ 1) :
    (free G p L R f g).qValue ≤ 1-δ/4900 :=
  Tableau.finite (face p L f) (face p R g) G p (fiber L p) (fiber R p)
    (loss L R f g old law test ht hq) hδ

omit [Nonempty I] [Nonempty Q] [Fintype I] [Fintype C] in
/-- Lift the old commuting witness through the two block samplers. -/
theorem honest (a : Blocks L) (b : Blocks R) (test : Reads L R f g old)
    (h : Mirrors old.V) : Mirrors (free G p L R f g).V :=
  mirrored G p L R f g a b old.V h (fun s i j => (test s i j).mp)

end MIPStar.GapFormal.ScalePrice.StagePlay
