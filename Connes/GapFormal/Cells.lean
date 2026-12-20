import Connes.GapFormal.Identities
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

/-- Overlap of the two spectral outcomes at a given cell (sec:square). -/
abbrev Overlap (x : Row H (Labels K)) (y : Col H) (a b : Pair m) : Prop :=
  (row W P x).measure.E a * (column P y).measure.E b ≠ 0

/-- Overlap forces the top row and third column to report the same character (sec:square). -/
lemma pass13 (h : Overlap W P r1 c3 a b) (v : Bits m) :
    leftView (H:=H) (L:=Labels K) r1 c3 a v = rightView (H:=H) W r1 c3 b v := by
  have hl := (top m).both v v a
  rw [joinZ] at hl
  exact same_sign (P:=(top m).measure) (Q:=(east m).measure) (a:=a) (b:=b)
    h ((east m).a.star v) hl ((east m).fst v b)

/-- Overlap forces the middle row and third column to report the same character (sec:square). -/
lemma pass23 (h : Overlap W P r2 c3 a b) (v : Bits m) :
    leftView (H:=H) (L:=Labels K) r2 c3 a v = rightView (H:=H) W r2 c3 b v := by
  have hl := (middle m).both v v a
  rw [joinX] at hl
  exact same_sign (P:=(middle m).measure) (Q:=(east m).measure) (a:=a) (b:=b)
    h ((east m).b.star v) hl ((east m).snd v b)

/-- The labeled row agrees with the first column on the selected chart (sec:square). -/
lemma pass31 (z : Labels K) (h : Overlap W P (r3 z) c1 a b) (v : Bits m) :
    leftView (H:=H) (r3 z) c1 a v = rightView (H:=H) W (r3 z) c1 b v := by
  have hr := (west m).both (W.charts.geometry.left z v) (W.charts.geometry.right z v) b
  rw [joinG W z v] at hr
  exact same_sign (P:=(bottom W z).measure) (Q:=(west m).measure) (a:=a) (b:=b)
    h ((bottom W z).a.star v) ((bottom W z).fst v a) hr

/-- The labeled row agrees with the second column on the selected chart (sec:square). -/
lemma pass32 (z : Labels K) (h : Overlap W P (r3 z) c2 a b) (v : Bits m) :
    leftView (H:=H) (r3 z) c2 a v = rightView (H:=H) W (r3 z) c2 b v := by
  have hr := (center m).both (W.charts.geometry.left z v) (W.charts.geometry.right z v) b
  rw [joinH W z v] at hr
  exact same_sign (P:=(bottom W z).measure) (Q:=(center m).measure) (a:=a) (b:=b)
    h ((bottom W z).b.star v) ((bottom W z).snd v a) hr

/-- The right character has the extra sign at the twisted cell (sec:square). -/
theorem pass33 (z : Labels K) (h : Overlap W P (r3 z) c3 a b) (v : Bits m) :
    leftView (H:=H) (r3 z) c3 a v = rightView (H:=H) W (r3 z) c3 b v := by
  let u := W.charts.geometry.left z v
  let w := W.charts.geometry.right z v
  have hs : ((bottom W z).a.M v * (bottom W z).b.M v)ᴴ =
      (bottom W z).a.M v * (bottom W z).b.M v := (bottom W z).joint.star (v,v)
  refine same_sign (P:=(bottom W z).measure) (Q:=(east m).measure) (a:=a) (b:=b)
    h hs ((bottom W z).both v v a) ?_
  change _ * (east m).measure.E b =
    sgn ((dot m).bit u w ^^ ((dot m).bit u b.1 ^^ (dot m).bit w b.2)) • (east m).measure.E b
  rw [twist,Matrix.smul_mul,(east m).both,smul_smul]
  simp only [u,w,sgn_xor]

#print axioms pass13
#print axioms pass23
#print axioms pass31
#print axioms pass32
#print axioms pass33
end MIPStar.GapFormal.Square
