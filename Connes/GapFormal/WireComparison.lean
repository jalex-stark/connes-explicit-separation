import Connes.GapFormal.WireRules
import Connes.GapFormal.ReplyCodec

/-! Dinur/paper/costprices.tex. Simultaneous equalities are a single
comparison. Every equality depends only on the transmitted fields. -/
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

/-- Boolean coordinates for all possible readout pairs (sec:prices). -/
abbrev Blocks (F : Type) := (Reply F → Bool) × (Reply F → Bool) → Bool

/-- Left tuple of active comparison bits with inactive entries set to false (sec:prices). -/
def takeL (x y : Prompt X Y F) (b : Reply F) : Blocks F :=
  fun z => if e.Edge x y z.1 z.2 then z.1 b else false
/-- Right tuple of active comparison bits with inactive entries set to false (sec:prices). -/
def takeR (x y : Prompt X Y F) (b : Reply F) : Blocks F :=
  fun z => if e.Edge x y z.1 z.2 then z.2 b else false

section Pure
omit [Fintype X] [Fintype Y] [Nonempty F]

/-- One tuple equality expresses every ordered comparison at the visible pair (sec:prices). -/
lemma collect (x y : Prompt X Y F) (b d : Reply F) :
    e.check x y b d ↔ e.takeL x y b = e.takeR x y d := by
  constructor
  · intro h
    funext z
    unfold takeL takeR
    split
    · exact h _ _ ‹_›
    · rfl
  · intro h f g he
    have := congrFun h (f,g)
    simpa only [takeL,takeR,if_pos he] using this

/-- Changing unused reply fields preserves acceptance in the given order (sec:prices). -/
lemma respects {x y : Prompt X Y F} {b b' d d' : Reply F}
    (h : e.check x y b d) (hb : Same x b' b) (hd : Same y d' d) :
    e.check x y b' d' := by
  intro f g he
  have hh := h f g he
  cases he <;> simp only [line,batch,full,short,Same,point,triple,fields] at hb hd hh ⊢ <;>
    rw [hb,hd] <;> exact hh

/-- The two-batch pilot always accepts (sec:prices). -/
lemma pilot (i : Site X Y) (u v : Batch F) (b d : Reply F) :
    e.verify (batch i u) (batch i v) b d := by
  apply decide_eq_true
  constructor <;> intro f g h <;> cases h

end Pure

omit [Nonempty F]
variable (m : Menu (Prompt X Y F))

/-- Combining both orders gives a comparison game (sec:prices). -/
theorem compares : Comparison (m.physical e.verify) := by
  refine ⟨Blocks F × Blocks F,inferInstance,
    fun x y b => (e.takeL x y b,e.takeR y x b),
    fun x y d => (e.takeR x y d,e.takeL y x d),?_⟩
  intro x y b d
  change e.verify x y b d = true ↔ _
  rw [verify,decide_eq_true_eq,e.collect,e.collect,Prod.mk.injEq,eq_comm (a:=e.takeL y x d)]

/-- The physical verifier depends only on the fields recovered by the codec (sec:prices). -/
theorem visible {c : Codec widths (Prompt X Y F) (Reply F)}
    (h : ∀ x b, Same x (c.get x (c.put x b)) b) : Visible (m.physical e.verify) c c := by
  intro x y b d hv
  have g := of_decide_eq_true (show e.verify x y b d from hv)
  exact decide_eq_true ⟨e.respects g.1 (h _ _) (h _ _),e.respects g.2 (h _ _) (h _ _)⟩

end Protocol
#print axioms Protocol.compares
#print axioms Protocol.visible
#print axioms Protocol.pilot
end MIPStar.GapFormal.ScalePrice.Wire
