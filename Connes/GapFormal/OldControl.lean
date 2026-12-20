import Connes.GapFormal.Partial
import Connes.GapFormal.Control
import Connes.GapFormal.Closed

/-! Dinur/paper/hybrid.tex. For a closed square the extra answer is
controlled by one old question, with mirrors on both sides. -/
noncomputable section
namespace MIPStar.GapFormal.Square
open MIPStar.Connes.Dinur BridgePath Affine
open scoped Classical
set_option maxHeartbeats 1000000

/-- Row alphabet of the closed trial including one hybrid row (sec:usesquare). -/
abbrev Left (K : ℕ) := Row Unit (Labels K)
/-- Column alphabet of the closed trial including one hybrid column (sec:usesquare). -/
abbrev Right := Col Unit

variable {m K : ℕ} {Z O U V D : Type} [Fintype O] (S : Synchronous Z O)
    (l r : Bits m → Z) (f : Bits m → O → U) (g : Bits m → O → V) (P : Reader D U V)

/-- The two branches are respectively controlled by a Z and an X half (sec:usesquare). -/
def askL (l r : Bits m → Z) (x : Left K) (s : Pair (m+m)) : Z :=
  match x with
  | .inl (.inl true) => r (halves m s.2).2
  | _ => l (halves m s.1).1

/-- On column 4 the second half is read from the hybrid string itself (sec:usesquare). -/
def askR (l r : Bits m → Z) (y : Right) (s : Pair (m+m)) : Z :=
  match y with
  | .inr true => r (halves m s.2).2
  | .inl (.inr _) => r (halves m s.1).2
  | _ => l (halves m s.1).1

/-- Construct Alice's closed answer from the two registers and the chosen old reply
(sec:usesquare). -/
def sendL (x : Left K) (a : Pair (m+m) × O) : ClosedOut m D :=
  (a.1, match x with
    | .inl (.inl true) => P.sendR (g (halves m a.1.2).2 a.2)
    | _ => P.sendL (f (halves m a.1.1).1 a.2))

/-- Construct Bob's closed answer from the two registers and the chosen old reply
(sec:usesquare). -/
def sendR (y : Right) (a : Pair (m+m) × O) : ClosedOut m D :=
  (a.1, match y with
    | .inr true => P.sendR (g (halves m a.1.2).2 a.2)
    | .inl (.inr _) => P.sendR (g (halves m a.1.1).2 a.2)
    | _ => P.sendL (f (halves m a.1.1).1 a.2))

/-- On the four consistency edges both the selected string and the decoded old answer coincide
(sec:usesquare). -/
theorem same_read {A : Type} (q : Bits m → Z) (u : Bits m → O → A) {x y : Bits m}
    {a b : O} (h : S.corr (q x) (q y) a b ≠ 0) (he : x = y) :
    u x a = u y b := by
  subst y
  rw [S.agree _ _ _ h]

#print axioms askL
#print axioms askR
#print axioms same_read
end MIPStar.GapFormal.Square
