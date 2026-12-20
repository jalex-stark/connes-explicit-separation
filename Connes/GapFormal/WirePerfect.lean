import Connes.GapFormal.BookChecks
import Connes.GapFormal.SyncSwap

/-! Dinur/paper/costdirect.tex, costreuse.tex. The old mirrored
measurement at the prompt's address supplies one label. Answer all
compatible local checks from that label. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

namespace Protocol
variable (e : Protocol X Y F)

variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

variable (b : e.Book d)
variable {Z D : Type} [Fintype D] (S : Synchronous Z D) (q : Site X Y → Z)
  (read : Site X Y → D → L)

/-- Construct a prompt-specific reply from the old label and its polynomial record (sec:direct). -/
def respond : Prompt X Y F → L → Reply F
  | .inl z, l => (b.word l z.2, Classical.arbitrary _)
  | .inr (.inl z), l =>
    (Classical.arbitrary _,fun s => e.compress z.2 s (b.reading l (e.atSlot z.2 s)),
      Classical.arbitrary _)
  | .inr (.inr (.inl (i,r))), l =>
    (Classical.arbitrary _, Classical.arbitrary _,
      (fun j => b.sums i r.1 j l,fun j => e.hash r.2 (b.reports i j (past j r.1) l)),
      Classical.arbitrary _)
  | .inr (.inr (.inr (i,⟨j,u⟩))), l =>
    (Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _,b.reports i j u l)

/-- Read the label from the synchronous outcome at the prompt's local address (sec:direct). -/
def answer (x : Prompt X Y F) (a : D) := e.respond d b x (read (site x) a)

/-- Equality for every pair of perfect records and every weight index (sec:direct). -/
def Accurate : Prop :=
  ∀ x y a c, S.corr (q (.inl x)) (q (.inr y)) a c ≠ 0 →
    ∀ k, d.f x y k (read (.inl x) a) = d.g x y k (read (.inr y) c)

variable (h : Accurate d S q read)
include h
omit [Nonempty F] [Fintype F] in
/-- The two supported labels agree on the initial cross comparison (sec:direct). -/
lemma crossed (i : Pair X Y) (a c : D)
    (hc : S.corr (q (front (back i))) (q (front i)) a c ≠ 0) :
    d.anchors.start (back i) (read (front (back i)) a) =
      d.anchors.start i (read (front i) c) := by
  rcases i with ⟨o,x,y,k⟩
  cases o
  · exact (h x y c a (by rw [S.symmetric]; exact hc) k).symm
  · exact h x y a c hc k

/-- Honest replies satisfy every compatible ordered comparison (sec:direct). -/
lemma honest_check (x y : Prompt X Y F) (a c : D)
    (hc : S.corr (q (site x)) (q (site y)) a c ≠ 0) :
    e.check x y (e.answer d b read x a) (e.answer d b read y c) := by
  intro f g he
  cases he with
  | P i z v w hv hw k =>
    have eq := S.agree (q i) a c hc
    subst c
    simp only [answer,respond,site,line,b.honest _ _ _ hv,b.honest _ _ _ hw]
  | J i u s w hw k =>
    have eq := S.agree (q i) a c hc
    subst c
    simp only [answer,respond,site,line,batch,b.honest _ _ _ hw]
  | A i r w hw k =>
    have eq := S.agree (q (front i)) a c hc
    subst c
    simp only [answer,respond,site,line,full,point,b.honest _ _ _ hw,b.last]
  | C i r j k =>
    have eq := S.agree (q (front i)) a c hc
    subst c
    simp only [answer,respond,site,full,short,triple,fields,b.before,b.after]
  | B i r u k =>
    simp only [answer,respond,site,full,b.first]
    exact congrArg k (crossed d S q read h i a c hc)

include b in
/-- Use the same synchronous strategy to supply all required perfect mirrors (sec:direct). -/
theorem perfect : Mirrors e.verify := by
  refine ⟨Z,D,inferInstance,S,fun x => q (site x),fun y => q (site y),
    e.answer d b read,e.answer d b read,?_⟩
  intro x y a c hc
  refine decide_eq_true ⟨e.honest_check d b S q read h x y a c hc,
    e.honest_check d b S q read h y x c a ?_⟩
  rwa [S.symmetric]

end Protocol
#print axioms Protocol.honest_check
#print axioms Protocol.perfect
end MIPStar.GapFormal.ScalePrice.Wire
