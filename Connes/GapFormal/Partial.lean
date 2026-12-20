import Connes.GapFormal.SquarePlay
import Connes.GapFormal.Halves

/-! Dinur/paper/hybrid.tex. Overlap on the hybrid edges forces equality
of precisely the portions of the old questions needed by their controls. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur Bridge BridgePath Affine Matrix
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {m K n : ℕ} [NeZero K] (W : Family (m+m) K n)
    {a b : Pair (m+m)}

/-- Use the hybrid as the unique auxiliary measurement (sec:usesquare). -/
abbrev extra (m : ℕ) (_ : Unit) := hybrid m

/-- The designated first half is shared by row 4 and column 1 (sec:usesquare). -/
theorem share41 (h : Overlap W (extra m) (r4 ()) c1 a b) :
    (halves m a.1).1 = (halves m b.1).1 := by
  funext i
  let v : Bits (m+m) := Pi.single (Fin.castAdd m i) 1
  have hl := (hybrid m).fst v a
  rw [hybrid_first i] at hl
  have he := same_sign (P:=(hybrid m).measure) (Q:=(west _).measure) (a:=a) (b:=b)
    h ((west _).a.star v) hl ((west _).fst v b)
  apply bit_inj
  simpa only [dot,v,single_one_dotProduct] using he

/-- The designated last half is shared by row 2 and column 4 (sec:usesquare). -/
theorem share24 (h : Overlap W (extra m) r2 (c4 ()) a b) :
    (halves m a.2).2 = (halves m b.1).2 := by
  funext i
  let v : Bits (m+m) := Pi.single (Fin.natAdd m i) 1
  have hr := (hybrid m).fst v b
  rw [hybrid_last i] at hr
  have he := same_sign (P:=(middle _).measure) (Q:=(hybrid m).measure) (a:=a) (b:=b)
    h ((middle _).b.star v) ((middle _).snd v a) hr
  apply bit_inj
  simpa only [dot,v,single_one_dotProduct] using he

/-- Both sides have the identical hybrid measurement at 44 (sec:usesquare). -/
theorem share44 (h : Overlap W (extra m) (r4 ()) (c4 ()) a b) : a = b := by
  by_contra hn
  exact h (proj_orthogonal (hybrid m).measure a b hn)

/-- Equality of every linear bit reading determines the word (sec:usesquare). -/
lemma read_equal {w : ℕ} {a b : Bits w}
    (h : (fun v => (dot w).bit v a) = fun v => (dot w).bit v b) : a = b := by
  apply dot_inj w
  funext v
  rw [dot_symm w a,dot_symm w b]
  exact congrFun h v

/-- The first ordinary cell shares its entire first register (sec:usesquare). -/
theorem share11 (h : Overlap W (extra m) r1 c1 a b) : a.1 = b.1 :=
  read_equal (views W (extra m) h)

/-- The second diagonal cell shares its entire second register (sec:usesquare). -/
theorem share22 (h : Overlap W (extra m) r2 c2 a b) : a.2 = b.2 :=
  read_equal (views W (extra m) h)

#print axioms share11
#print axioms share22
#print axioms share41
#print axioms share24
#print axioms share44
end MIPStar.GapFormal.Square
