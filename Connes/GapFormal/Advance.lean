import Connes.GapFormal.ClosedMirrors

/-! Dinur/paper/data.tex. Allocate an independent old-game copy for
each of the four possible data cells, using the two relevant readouts
on each prompt. The unused measurements can be summed out locally (sec:usesquare). -/
noncomputable section

namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur BridgePath Affine
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2048

variable {m K n : ℕ} [NeZero K] {U V : Type} (W : Family m K n)
    (old : Bits m → Bits m → U → V → Bool)

/-- Terminal row indices with no fourth role. -/
private abbrev LastRow (K : ℕ) := Row Empty (Labels K)
/-- Terminal column indices with no fourth role. -/
private abbrev LastCol := Col Empty

/-- Choose the old row copy associated to a terminal row. -/
private def ri : LastRow K → Bool
  | .inl (.inl i) => i
  | _ => false

/-- Choose the old column copy associated to a terminal column. -/
private def cj : LastCol → Bool
  | .inr j => j
  | _ => false

/-- Enumerate the four pairs of binary choices. -/
private def four := Fintype.equivFin (Bool × Bool)

/-- Ask the two data questions on their respective copies. -/
private def question {Z : Type} (l r : Bits m → Z) (z : LastRow K ⊕ LastCol)
    (s : Pair m) (k : Fin (Fintype.card (Bool × Bool))) : Z :=
  match z with
  | .inl _ => l (dataLeft s (four.symm k).2)
  | .inr _ => r (dataRight s (four.symm k).1)

/-- Select the two old answers needed on the left. -/
private def readL {D : Type} (f : Bits m → D → U) (x : LastRow K)
    (s : Pair m × (Fin (Fintype.card (Bool × Bool)) → D)) : FinalOut m U :=
  (s.1,f (dataLeft s.1 false) (s.2 (four (ri x,false))),
    f (dataLeft s.1 true) (s.2 (four (ri x,true))))

/-- Select the two old answers needed on the right. -/
private def readR {D : Type} (g : Bits m → D → V) (y : LastCol)
    (s : Pair m × (Fin (Fintype.card (Bool × Bool)) → D)) : FinalOut m V :=
  (s.1,g (dataRight s.1 false) (s.2 (four (false,cj y))),
    g (dataRight s.1 true) (s.2 (four (true,cj y))))

omit [NeZero K] in
/-- The selected outcomes satisfy the extra data test. -/
private lemma data_ok {Z D : Type} [Fintype D] (S : Synchronous Z D)
    (l r : Bits m → Z) (f : Bits m → D → U) (g : Bits m → D → V)
    (win : ∀ x y a b, S.corr (l x) (r y) a b ≠ 0 → old x y (f x a) (g y b) = true)
    (x : LastRow K) (y : LastCol)
    (s t : Pair m × (Fin (Fintype.card (Bool × Bool)) → D))
    (h : (S.pow _).corr (question l r (.inl x) s.1)
      (question (K:=K) l r (.inr y) t.1) s.2 t.2 ≠ 0) :
    (dataTrial old).extra x y (readL f x s) (readR g y t) = true := by
  have hn := S.proj h (four (ri x,cj y))
  simp only [question,Equiv.symm_apply_apply] at hn
  have he := win _ _ _ _ hn
  rcases x with ((i|i)|z) <;> rcases y with (u|j)
  all_goals try rfl
  · cases i <;> cases j <;> exact he

/-- The final, non-comparison trial still has a perfectly winning commuting strategy at every
cell. -/
theorem last_mirrors (hm : Mirrors old) : Mirrors (cell (terminalTrial old W)) := by
  obtain ⟨Z,D,_,S,l,r,f,g,win⟩ := hm
  let P : Empty → Prompt m (Pair m) := Empty.elim
  let R := (resource W P).control (S.pow (Fintype.card (Bool × Bool))) id (question l r)
  refine ⟨_,_,_,R,Sum.inl,Sum.inr,readL f,readR g,?_⟩
  intro x y a b h
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp h
  have he := views W P (support W P ha)
  have hd := data_ok old S l r f g win x y a b hb
  simp only [cell, decide_eq_true_eq]
  exact ⟨Prod.ext he rfl,hd⟩

end MIPStar.GapFormal.Square

/-! Dinur/paper/segment.tex and schedules.tex. Compose the finite and commuting
reductions for an entire closed or terminal power. -/
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgePath Affine
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m K n b h j r t : ℕ} [NeZero K] {v w : ℝ}

/-- A full closed square followed by all-position affine inspection. No unverified hypotheses on
measurements or decoded strategies remain (sec:segment). -/
theorem Stage.closed (input : Stage m v) (hu : v < 1) (hw : 0 ≤ w)
    (W : Family (m+m) K n) (hn : 0 < n) (L : Layout Unit K b h j r t 2)
    (cap : let z := (Rates.bits b b h j r 2 t 2).closedPrice (bias K n)
           z^2 / (1-v+z^2) ≤ w) :
    Stage b w := by
  obtain ⟨U,V,_,_,_,_,old,⟨C,_,f,g,cmp⟩,hm,hq⟩ := input
  obtain ⟨D,_,_,_,⟨P⟩⟩ := reader_exists (U:=U) (V:=V)
  have mir := Square.closed_mirrors W P f g old cmp hm
  refine side_stage L.rows L.cols (closedTrial P f g W) hw mir (fun _ _ _ _ => rfl) ?_
  intro s hs
  exact (closed_prices (b:=b) (h:=h) (j:=j) (r:=r) (t:=t)
    P f g W old hn cmp hq hu s hs).trans cap

/-- The three-role final verifier, including all four extra predicates (sec:segment). -/
theorem Stage.terminal (input : Stage m v) (hv : 0 ≤ v) (hu : v ≤ 0.000317)
    (W : Family m K n) (hn : 0 < n) (L : Layout Empty K b h j r t 1)
    (cap : (Rates.bits b b h j r 2 t 1).endPrice (bias K n) v ≤ 0.964607) :
    Bound b 0.495 := by
  obtain ⟨U,V,_,_,_,_,old,_,hm,hq⟩ := input
  exact side_finish L.rows L.cols (terminalTrial old W) (by norm_num)
    (Square.last_mirrors W old hm) (terminal_prices old W hn hq hv hu cap)

end MIPStar.GapFormal
