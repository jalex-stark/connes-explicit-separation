import Connes.GapFormal.FirstBounds

/-! costfirst.tex. Every lost position is seen by a comparison bit or a legality row. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (c : Check) (d : Bool) (p : Pair F)

/-- Comparison and legality row at an embedded grid point (sec:intermediate). -/
def row (l : Wide.Outcome F) (x : Cells) :=
  terms r e c d p (grid r x) (read l (grid r x))

variable (q : Fintype.card F = 2^18) [DecidableEq F]
include q

/-- Winning honest records give equal rows on the grid (sec:intermediate). -/
theorem perfect_row {a b : Record F} (h : (original e).V p.1 p.2 a b = true) (x : Cells) :
    row r e c false p (some (encode r e a)) x =
    row r e c true p (some (encode r e b)) x := by
  have k := (c.win ..).mp ((accepts e _ _ _ _).mp h (position e x))
  funext i
  simp only [row,read,label,Option.getD_some,encode,agrees]
  rcases i with i|i
  · simp only [terms,summary_exact r e c q,k i]
  · simp only [terms,(r.legal _).mpr (show ∃ j, r.sym j = r.sym (a (position e x)) from
      ⟨_,rfl⟩),(r.legal _).mpr (show ∃ j, r.sym j = r.sym (b (position e x)) from
      ⟨_,rfl⟩),ite_self]

omit q [DecidableEq F] [Fintype F] in
/-- A legal readout agrees with the encoding of its extracted symbol (sec:intermediate). -/
lemma legal_read (a : Wide.Outcome F) (s : Seed.Domain F)
    (h : phi (read a (grid r (cellOf e s))) = 0) :
    read a (grid r (cellOf e s)) = r.sym (recover r e a s) := by
  obtain ⟨i,k⟩ := (r.legal _).mp h
  rw [recover,← k,Function.leftInverse_invFun r.sym.injective i]

/-- A losing pair of extracted records forces a differing comparison row (sec:intermediate). -/
theorem witness {a b : Wide.Outcome F}
    (h : (original e).V p.1 p.2 (recover r e a) (recover r e b) ≠ true) :
    ∃ x, row r e c false p a x ≠ row r e c true p b x := by
  by_contra! k
  refine h ((accepts e _ _ _ _).mpr fun s => (c.win ..).mpr fun i => ?_)
  have j := k (cellOf e s)
  have l := congrFun j (.inr false)
  have t := congrFun j (.inr true)
  simp only [row,terms,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false] at l t
  have w := congrFun j (.inl i)
  simp only [row,terms,legal_read r e a s l,legal_read r e b s t.symm,
    summary_exact r e c q,recover_position] at w
  exact (algebraMap Bit F).injective w

#print axioms perfect_row
#print axioms witness
end MIPStar.GapFormal.ScalePrice.First
