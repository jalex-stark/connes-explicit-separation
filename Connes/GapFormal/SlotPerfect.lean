import Connes.GapFormal.SlotModes

/-! costfirst.tex. Honest strategy on supported and unsupported cells. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First.Slot
open Signal (Draw)
open Arc Stage Finset
open Wide (V Answer Lines through readAt Outcome)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
variable {F A B Z : Type} [Field F] [Fintype F]
local notation "U" => Draw.uniform

variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

variable (q : Fintype.card F = 2^18)
include q

/-- Compatible old records pass the visible verifier even off the question support
(sec:intermediate). -/
theorem compatible_win (x y : Prompt F) (a b : Record F)
    (h : Compatible e (query d false x) (query d true y) a b) :
    (game r e c d).V x y (localReply r e c d false x a) (localReply r e c d true y b) =
      true := by
  simp only [game,cell,decide_eq_true_eq]
  by_cases p : ∃ s, pair d s = (x,y)
  · obtain ⟨⟨s,v,w⟩,he⟩ := p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [visible_at,actual]
    split
    · simp only [idealTest,compareAt,ask,take,Bool.false_eq_true,ite_false,ite_true,
        local_at] at h ⊢
      exact coincide r e c q _ _ s.2 (bearing v) (bearing w) a b _ _ (fun i j => by
        rw [query_at d false s v i,query_at d true s w j] at h
        exact h)
    · rfl
  · rw [visible,dif_neg p]
    rfl

/-- A synchronous list witnessing perfect play on every question pair (sec:intermediate). -/
theorem mirrors : Mirrors (game r e c d).V := by
  obtain ⟨Z,D,_,S,l,f,h⟩ := typed e
  refine ⟨Z,D,_,S,fun x => l (query d false x),fun y => l (query d true y),
    fun x a => localReply r e c d false x (f (query d false x) a),
    fun y b => localReply r e c d true y (f (query d true y) b),?_⟩
  exact fun x y a b k => compatible_win r e c d q x y _ _ (h _ _ _ _ k)

/-- The one-slot physical game has perfect commuting value (sec:intermediate). -/
theorem co : (game r e c d).coValue = 1 :=
  Mirrors.co_one _ (mirrors r e c d q) (by rw [total]; norm_num)

#print axioms compatible_win
#print axioms mirrors
#print axioms co
end MIPStar.GapFormal.ScalePrice.First.Slot
