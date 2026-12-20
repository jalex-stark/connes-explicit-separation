import Connes.GapFormal.CastReference

/-! sec:packed. Using the old synchronous list in either order. -/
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

variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
variable {Z D : Type} [Fintype D] (S : Synchronous Z D) (l r : Q → Z) (u w : Q → D → I)
    {a b : Fine Q V} {m n : D}

/-- Require supported old outcomes to give equal summaries under the sampled questions
(sec:packed). -/
def Accurate :=
  ∀ s i j, S.corr (l (L.ask s)) (r (R.ask s)) i j ≠ 0 →
    f s (u (L.ask s) i) = g s (w (R.ask s) j)

/-- Data prompts use the other old player. Joint prompts use the local old player (sec:packed). -/
def choose {H U₀ : Type} (l r : Q → U₀) : Role H → Fine Q V → U₀
  | .one, a => r (R.ask a.1.1)
  | _, a => l a.2.1

/-- Acceptance after selecting the local old responses from the fine outcomes (sec:packed). -/
def pass (i : AKey) (j : BKey) (a b : Fine Q V) (m n : D) :=
  OK G p L R f g i j a b (choose R u w i a m) (choose L w u j b n)

omit [Fintype I] [Fintype C] in
/-- Verify the left joint measurement against the right data (sec:packed). -/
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
/-- Verify the right joint measurement against the left data (sec:packed). -/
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
/-- Verify both old summaries and the common seed together (sec:packed). -/
lemma dataBoth (good : Accurate L R f g S l r u w) (h : overlapAt G p L R .one .one a b)
    (q : S.corr (r (R.ask a.1.1)) (l (L.ask b.1.1)) m n ≠ 0) :
    pass G p L R f g u w .one .one a b m n := by
  have t := seed G p L R h
  rw [t,S.symmetric] at q
  change mismatch (a.1.1,g a.1.1 (w (R.ask a.1.1) m))
    (b.1.1,f b.1.1 (u (L.ask b.1.1) n)) = false
  rw [t,good _ _ _ q]
  exact match_eq rfl

#print axioms dataLeft
#print axioms dataRight
#print axioms dataBoth
end MIPStar.GapFormal.ScalePrice.StagePlay
