import Connes.GapFormal.Cells
import Connes.GapFormal.Entangled
import Connes.GapFormal.Views

/-! Dinur/paper/squaremeasure.tex. Verify all nine comparisons, with
a common mirrored resource available on the two players' question sets. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix
set_option maxHeartbeats 360000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K] {H : Type} (W : Family m K n)
    (P : H → Prompt m (Pair m)) {a b : Pair m}

/-- Character equality holds as a function on the entire mask space (sec:square). -/
theorem views {x : Row H (Labels K)} {y : Col H} (h : Overlap W P x y a b) :
    leftView x y a = rightView W x y b := by
  funext v
  rcases x with ((i|i)|z)
  · cases i <;> rcases y with ((⟨⟩|j)|j)
    · exact pass13 W P h v
    · rfl
    · cases j
      · exact same_sign (P:=(top m).measure) (Q:=(west m).measure) (a:=a) (b:=b)
          h ((top m).a.star v) ((top m).fst v a) ((west m).fst v b)
      · exact same_sign (P:=(top m).measure) (Q:=(center m).measure) (a:=a) (b:=b)
          h ((top m).b.star v) ((top m).snd v a) ((center m).fst v b)
    · exact pass23 W P h v
    · rfl
    · cases j
      · exact same_sign (P:=(middle m).measure) (Q:=(west m).measure) (a:=a) (b:=b)
          h ((middle m).a.star v) ((middle m).fst v a) ((west m).snd v b)
      · exact same_sign (P:=(middle m).measure) (Q:=(center m).measure) (a:=a) (b:=b)
          h ((middle m).b.star v) ((middle m).snd v a) ((center m).snd v b)
  · rfl
  · rcases y with ((⟨⟩|j)|j)
    · exact pass33 W P z h v
    · rfl
    · cases j
      · exact pass31 W P z h v
      · exact pass32 W P z h v

variable [Fintype H]

/-- Combined synchronous strategy including the optional fourth prompt (sec:square). -/
def resource : Synchronous (Row H (Labels K) ⊕ Col H) (Pair m) :=
  entangled (fun z => (Sum.elim (row W P) (column P) z).measure)

/-- Nonzero mirrored correlation implies overlap of the selected prompt projections (sec:square). -/
theorem support {x : Row H (Labels K)} {y : Col H}
    (h : (resource W P).corr (.inl x) (.inr y) a b ≠ 0) : Overlap W P x y a b :=
  bell_support (x:=Sum.inl x) (y:=Sum.inr y) (a:=a) (b:=b)
    (fun z => (Sum.elim (row W P) (column P) z).measure) h

#print axioms views
#print axioms resource
#print axioms support
end MIPStar.GapFormal.Square
