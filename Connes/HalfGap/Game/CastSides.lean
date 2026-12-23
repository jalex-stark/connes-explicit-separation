import Connes.HalfGap.Base
import Connes.HalfGap.Game.FieldFee
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.Limits
import Connes.HalfGap.Game.LogCosts
import Connes.HalfGap.Game.PanelBound
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Game.TileMask
import Connes.HalfGap.Lemmas.Samples
import Connes.HalfGap.Lemmas.WideCoarse

/-! One fine answer space and the honest first-stage measurements. Here an "old" answer or
player is one of the repeated game before this first stage is added. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open ScalePrice.StagePlay (sqr extn sqr_eq extn_eq omit_l omit_r)
open ScalePrice.Bell (reflected pass11)
open ScalePrice.Tableau (Role)
open BridgeHybrid (group mismatch)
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
def face : ScalePrice.Panel.Face Q V I C (Answer Q V I) (Answer Q V I) where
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
  | .one => sqr (L.ask 0,0) (ScalePrice.Bell.top p).measure
  | .two => sqr (L.ask 0,0) (ScalePrice.Bell.middle p).measure
  | .three i => sqr (L.ask 0,0) (ScalePrice.Bell.bottom p (G.plane p i)).measure
  | .ask => extn (0,0) (jointRead p L)
  | .mirror => extn (0,0) (jointRead p R)
  | .ref i => extn (0,0) (refRead p R i)

/-- Honest column measurement on the padded fine alphabet. -/
def column : BKey → Projectors (Fine Q V) (V × V)
  | .one => sqr (L.ask 0,0) (ScalePrice.Bell.west p).measure
  | .two => sqr (L.ask 0,0) (ScalePrice.Bell.center p).measure
  | .three _ => sqr (L.ask 0,0) (ScalePrice.Bell.east p).measure
  | .ask => extn (0,0) (jointRead p R)
  | .mirror => extn (0,0) (jointRead p L)
  | .ref i => extn (0,0) (refRead p L i)

/-- Place both players' prompt measurements in one indexed family. -/
def list : AKey ⊕ BKey → Projectors (Fine Q V) (V × V) :=
  Sum.elim (row G p L R) (column p L R)

/-- Require a nonzero product of row and column outcome projectors. -/
def overlapAt (i : AKey) (j : BKey) (a b : Fine Q V) :=
  (row G p L R i).E a * (column p L R j).E b ≠ 0

end MIPStar.GapFormal.HalfGap.StagePlay
end

/-! The seven square comparisons on padded answers. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open ScalePrice.StagePlay (sqr extn sqr_eq extn_eq omit_l omit_r)
open ScalePrice.Bell (reflected pass11)
open ScalePrice.Tableau (Role)
open BridgeHybrid (group mismatch)
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
variable {a b : Fine Q V} (m n : I)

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
  have w := ScalePrice.Bell.pass12 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom middle comparison. -/
lemma cell32 (i : Label) (h : overlapAt G p L R (.three i) .two a b) :
    OK G p L R f g (.three i) .two a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := ScalePrice.Bell.pass32 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom left comparison. -/
lemma cell31 (i : Label) (h : overlapAt G p L R (.three i) .one a b) :
    OK G p L R f g (.three i) .one a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := ScalePrice.Bell.pass31 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the bottom right comparison including the offset. -/
lemma cell33 (i : Label) (h : overlapAt G p L R (.three i) (.three ()) a b) :
    OK G p L R f g (.three i) (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := ScalePrice.Bell.pass33 p (G.plane p i) (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the first row and last column comparison. -/
lemma cell13 (h : overlapAt G p L R .one (.three ()) a b) :
    OK G p L R f g .one (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := ScalePrice.Bell.pass13 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the second row and last column comparison. -/
lemma cell23 (h : overlapAt G p L R .two (.three ()) a b) :
    OK G p L R f g .two (.three ()) a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := ScalePrice.Bell.pass23 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

omit [Fintype I] [Fintype C] in
/-- Verify the second row and first column comparison. -/
lemma cell21 (h : overlapAt G p L R .two .one a b) :
    OK G p L R f g .two .one a b m n := by
  rw [overlapAt,row,column,sqr_eq,sqr_eq] at h
  have w := ScalePrice.Bell.pass21 p (a:=a.1) (b:=b.1) (omit_r (omit_l h))
  exact solid w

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
  exact match_eq (Bell.full p L u (a:=a.1) (b:=b.2) i (M:=(ScalePrice.Bell.middle p).measure)
    (omit_r (omit_l h)) (fun k => (ScalePrice.Bell.middle p).snd k a.1))

omit [Fintype I] [Fintype C] in
/-- Verify Bob's full block against Alice's reference. -/
lemma blockB (u : Blocks R) (i : Fin 3) (h : overlapAt G p L R (.ref i) .two a b) :
    OK G p L R f g (.ref i) .two a b m n := by
  rw [overlapAt,row,column,extn_eq,sqr_eq] at h
  have q := reflected (M:=refRead p R i) (N:=(ScalePrice.Bell.center p).measure) (a:=a.2) (b:=b.1)
    (omit_r (omit_l h))
  exact match_eq (Bell.full p R u (a:=b.1) (b:=a.2) i (M:=(ScalePrice.Bell.center p).measure)
    q (fun k => (ScalePrice.Bell.center p).snd k b.1))

end MIPStar.GapFormal.HalfGap.StagePlay
end

/-! Using the old synchronous list in either order. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open ScalePrice.StagePlay (sqr extn sqr_eq extn_eq omit_l omit_r)
open ScalePrice.Bell (reflected pass11)
open ScalePrice.Tableau (Role)
open BridgeHybrid (group mismatch)
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
variable {Z D : Type} [Fintype D] (S : Synchronous Z D) (l r : Q → Z) (u w : Q → D → I)
    {a b : Fine Q V} {m n : D}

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

omit [Fintype I] [Fintype C] in
/-- Supported outcomes pass every ordered pair of prompt roles. -/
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

end MIPStar.GapFormal.HalfGap.StagePlay
end

/-! Transfer from the actual old distribution to the free-game gap. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.StagePlay
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
open Bell Sampler Tableau
open ScalePrice.StagePlay (sqr extn sqr_eq extn_eq omit_l omit_r)
open ScalePrice.Bell (reflected pass11)
open ScalePrice.Tableau (Role)
open BridgeHybrid (group mismatch)
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
open ScalePrice.Passage (Prior)
open Signal (Draw)
variable (old : Game Q Q I I) {δ : ℝ}

/-- The actual old question law is generated by the coupled seed. -/
def Law := ∀ h : Q → Q → ℝ,
  GapFormal.avg old h = (Draw.uniform V).E (fun s => h (L.ask s) (R.ask s))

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
  have t : BridgeJoin.reject old (L.ask s) (R.ask s) = ScalePrice.Passage.loses f g s := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    have t := test s a b
    simp [BridgeJoin.reject,ScalePrice.Passage.loses,mismatch,← t]
  rw [t]
variable [Nonempty I] [Nonempty Q]

/-- Deduce the finite-dimensional loss of the independent question game. -/
theorem finite (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-0.38562) :
    (free G p L R f g).qValue ≤ 1-0.38562/5218.376 :=
  Tableau.finite (face p L f) (face p R g) G p (Sampler.fiber L p) (Sampler.fiber R p)
    (loss L R f g old law test ht hq)

omit [Nonempty I] [Nonempty Q] [Fintype I] [Fintype C] in
/-- Lift the old commuting witness through the two block samplers. -/
theorem honest (a : Blocks L) (b : Blocks R) (test : Reads L R f g old)
    (h : Mirrors old.V) : Mirrors (free G p L R f g).V :=
  mirrored G p L R f g a b old.V h (fun s i j => (test s i j).mp)

end MIPStar.GapFormal.HalfGap.StagePlay
end

/-! The one-slot paired game reuses the old verified rank exceptions and transcripts. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (r : Root F) (e : Frame F) (c : Check) (d : Control F)

abbrev Law (F : Type) [Field F] [Fintype F] := Draw (Prompt F × Prompt F)
variable (p : Law F)

/-- The same comparison is used before and after conditioning unused high bits. -/
def cell (x y : Prompt F) :=
  Slot.cell r e c d.old (forget d false x) (forget d true y)

def game : Game (Prompt F) (Prompt F) (Answer F) (Answer F) where
  w x y := p.w (x,y)
  w_nonneg _ _ := p.pos _
  V := cell r e c d

theorem comparison : Comparison (game r e c d p) :=
  ⟨Triple F,inferInstance,fun x y => (ScalePrice.First.Slot.visible r e c d.old
    (forget d false x) (forget d true y)).1,
    fun x y => (ScalePrice.First.Slot.visible r e c d.old (forget d false x) (forget d true y)).2,
    fun _ _ _ _ => decide_eq_true_iff⟩

lemma total : (game r e c d p).total = 1 := by
  have h := p.total
  rw [Fintype.sum_prod_type] at h
  exact h

theorem draw (v : Prompt F → Prompt F → ℝ) :
    avg (game r e c d p) v = p.E fun z => v z.1 z.2 := by
  simp only [avg,Game.μ,total,div_one,Draw.E]
  conv_rhs => rw [Fintype.sum_prod_type]
  rfl

/-- The physical one-slot law, before analysis by conditioning. -/
def law : Law F := (U (Vault F)).map fun s => (ask d false s,ask d true s)

theorem physical (v : Prompt F → Prompt F → ℝ) :
    GapFormal.avg (game r e c d (law d)) v = (U (Vault F)).E fun s => v (ask d false s) (ask d true s) :=
  (draw r e c d _ _).trans (Draw.map_E _ _ _)

theorem cell_eq (s : Vault F) (a b : Answer F) :
    cell r e c d (ask d false s) (ask d true s) a b =
      decide ((Slot.actual r e c d.old (seed d s)).1 a =
        (Slot.actual r e c d.old (seed d s)).2 b) := by
  rw [cell,prompt_eq,prompt_eq,Slot.cell,Slot.visible_at]

/-- The old list strategy precomposed with the two visible maps. -/
theorem mirrors (q : Fintype.card F = 2^18) : Mirrors (cell r e c d) := by
  obtain ⟨Z,D,_,S,l,k,f,g,h⟩ := Slot.mirrors r e c d.old q
  exact ⟨Z,D,inferInstance,S,l ∘ forget d false,k ∘ forget d true,
    f ∘ forget d false,g ∘ forget d true,fun x y a b => h _ _ a b⟩

end MIPStar.GapFormal.HalfGap.Feed
end

/-! The 16,934-fold intermediate game, its seed law, readouts and honest strategy. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    (r : Root F) (e : Frame F) (c : Check) (d : Control F)
set_option maxRecDepth 2048

def intermediate := (game r e c d (law d)).pow 16934

lemma prior : StagePlay.Law (plan d false) (plan d true) (intermediate r e c d) :=
  ScalePrice.Feed.generated _ _ _ (physical r e c d)

lemma nonzero : (intermediate r e c d).total ≠ 0 := by
  rw [intermediate,Game.total_pow,total,one_pow]
  exact one_ne_zero

def report (i : Side) (s : Board F) (a : Reply F) : Receipt F :=
  fun j => let z := Slot.actual r e c d.old (seed d (s j))
           if i then z.2 (a j) else z.1 (a j)

lemma reads : StagePlay.Reads (plan d false) (plan d true)
    (report r e c d false) (report r e c d true) (intermediate r e c d) := by
  intro s a b
  simp only [intermediate,Game.pow,game,ask_eq,cell_eq,
    decide_eq_true_eq,report,funext_iff,Bool.false_eq_true,if_false,if_true]

theorem joint_mirrors (q : Fintype.card F = 2^18) :
    Mirrors (intermediate r e c d).V := by
  obtain ⟨Z,D,_,S,l,h,f,g,win⟩ := mirrors r e c d q
  refine ⟨_,_,_,S.pow 16934,fun x i => l (x i),fun y i => h (y i),
    fun x a i => f (x i) (a i),fun y b i => g (y i) (b i),?_⟩
  intro x y a b k
  simp only [intermediate,Game.pow,decide_eq_true_eq]
  exact fun i => win _ _ _ _ (S.proj k i)

end MIPStar.GapFormal.HalfGap.Feed
end
