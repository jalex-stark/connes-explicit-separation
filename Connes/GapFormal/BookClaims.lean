import Connes.GapFormal.FormatChecks
import Connes.GapFormal.ChallengeLaw

/-! Dinur/paper/costpacked.tex and costtranscript.tex. General readout
of a label, its partial sums and its degree-56 reports. -/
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

/-- All displayed identities hold at a fixed label. Failure can use a default label since it is
excluded from successful comparisons (sec:packed). -/
structure Book where
  reading : L → Point F → F
  word : L → Line F → Word F
  honest : ∀ l z w, (e.lines z).w w ≠ 0 → e.scalar z (word l w) = reading l z
  sums : Pair X Y → Point F → Fin 19 → L → F
  reports : Pair X Y → (j : Fin 18) → Past F j → L → Report F
  first : ∀ i z, sums i z 0 = d.anchors.start i
  last : ∀ i z l, sums i z (Fin.last 18) l = e.last i z (reading l z)
  before : ∀ i z j l, sums i z j.castSucc l = e.total (reports i j (past j z) l)
  after : ∀ i z j l, sums i z j.succ l = e.eval (z j) (reports i j (past j z) l)

variable (b : e.Book d)

/-- Read the reported claims and the true partial sums along the same continuation (sec:packed). -/
def claims : Claims d.anchors (Reply F) (Packet F) where
  tell _ _ j r := r.2.2.1.1 j
  truth i r := b.sums i r.1
  first i r := b.first i r.1

/-- The cross comparison checks equality of the two initial claims (sec:packed). -/
theorem initial : (e.sampler d).Initial (e.claims d b) e.verify := by
  rintro ⟨i,r,u⟩ a c h
  exact e.test (f:=fun a => a.2.2.1.1 0) (g:=fun c => c.2.2.1.1 0)
    (x:=full (back i) u) (y:=full i r) (b:=a) (d:=c) h (Edge.B i r u)

omit [Fintype X] [Fintype Y] [Nonempty F] [DecidableEq F]

/-- A passing pair of lines has equal values at the selected point (sec:packed). -/
theorem compare_line {i : Site X Y} {z : Point F} {w v : Line F}
    (hw : (e.lines z).w w ≠ 0) (hv : (e.lines z).w v ≠ 0)
    {a c} (h : e.verify (line i w) (line i v) a c) :
    e.scalar z a.1 = e.scalar z c.1 :=
  e.test (f:=fun a => e.scalar z a.1) (g:=fun c => e.scalar z c.1) h
    (Edge.P i z w v hw hv)

/-- A passing batch digest matches the compressed line value at the sampled slot (sec:packed). -/
theorem compare_batch {i : Site X Y} {u : Batch F} {s : Fin 12} {w : Line F}
    (hw : (e.lines (e.atSlot u s)).w w ≠ 0)
    {a c} (h : e.verify (line i w) (batch i u) a c) :
    e.compress u s (e.scalar (e.atSlot u s) a.1) = c.2.1 s :=
  e.test (f:=fun a => e.compress u s (e.scalar (e.atSlot u s) a.1))
    (g:=fun c => c.2.1 s) h (Edge.J i u s w hw)

/-- A passing line and full prompt agree on the final claim (sec:packed). -/
theorem compare_full {i : Pair X Y} {r : Packet F} {w : Line F}
    (hw : (e.lines r.1).w w ≠ 0) {a c} (h : e.verify (line (front i) w) (full i r) a c) :
    e.point i r a = c.2.2.1.1 (Fin.last 18) :=
  e.test (f:=e.point i r) (g:=fun c => c.2.2.1.1 (Fin.last 18)) h (Edge.A i r w hw)

/-- A passing prefix agrees on both adjacent claims and the hash (sec:packed). -/
theorem compare_prefix {i : Pair X Y} {r : Packet F} {j : Fin 18}
    {a c} (h : e.verify (full i r) (short i j (past j r.1)) a c) :
    triple j a = e.fields r j c := e.test (f:=triple j) (g:=e.fields r j) h (Edge.C i r j)

end Protocol
#print axioms Protocol.claims
#print axioms Protocol.initial
#print axioms Protocol.compare_line
#print axioms Protocol.compare_batch
#print axioms Protocol.compare_full
#print axioms Protocol.compare_prefix
end MIPStar.GapFormal.ScalePrice.Wire
