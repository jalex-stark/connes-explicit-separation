module

public import Connes.WireLabels
public import Connes.SquarePerfect

@[expose] public section
/-! WIRE §2. A full pair of opposite sides fixes a sign query. The
pinning certificate identifies occurrences of this query, including
the second magic row when both labels are the identity. -/
namespace MIPStar.Connes.Wire

open Square Win
variable {n m w : ℕ} (c : Board n m)

def mode (x : Fin n) := (c.row x).getD 1

def port (x : Fin n) (j : J) (p : K) : Option (Fin m × Bool) :=
  if (c.row x).isSome then some (c.Y j,false) else c.slot x j p

def full_match (x y : Fin n) (j : J) (p : K) : Bool :=
  (port c x j p).isSome && (port c x j p == port c y j p)

def agree (x : Fin n) (j : J) (q : Fin n × J) : Bool :=
  (j == q.2) && (mode c x == mode c q.1) &&
    (x == q.1 || (full_match c x q.1 j 0 && full_match c x q.1 j 1))

def valid (s : Plan n w) : Bool :=
  (List.finRange n).all fun x => (List.finRange 3).all fun j =>
    !(live c x j) || agree c x j (s.rep (s.addr x j))

variable {c} {s : Plan n w}

theorem pins (h : valid c s = true) (x : Fin n) (j : J) (t : live c x j = true) :
    agree c x j (s.rep (s.addr x j)) = true := by
  have u := List.all_eq_true.mp (List.all_eq_true.mp h x (by simp)) j (by simp)
  simpa only [t,Bool.not_true,Bool.false_or] using u

variable {G : Type} [Group G] {z : Fin m → K → G} {v : Fin n → I → G} {l : G}

def edgeValue (c : Board n m) (v : Fin n → I → G) (x : Fin n) (j : J) (p : K) : G :=
  let a := rowPot (c.row x) (v x)
  a (ends j p).1 * (a (ends j p).2)⁻¹

theorem frame_value {x : Fin n} {i : J} (h : c.row x = some i) (j : J) (p : K) :
    edgeValue c v x j p = 1 := by simp [edgeValue,h,rowPot]

/-- Actual labels read by an occurrence in the chosen exact solution. -/
theorem port_value (u : ∀ y j, c.col y = some j → ∀ p, z y p = 1) (h : c.Fits l z v)
    (x : Fin n) (j : J) (p : K) {y : Fin m} {f : Bool}
    (e : port c x j p = some (y,f)) : edgeValue c v x j p = (if f then l else 1)*z y p := by
  cases t : c.row x with
  | some i =>
    simp [port,t] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [frame_value t,u _ _ (c.colY j)]
    simp
  | none =>
    simp only [port,t,Option.isSome_none,Bool.false_eq_true,ite_false] at e
    have k := h x j p
    rw [e] at k
    simp only [edgeValue,t,rowPot,ite_true]
    exact k

theorem same_value (u : ∀ y j, c.col y = some j → ∀ p, z y p = 1) (h : c.Fits l z v)
    {x y : Fin n} {j : J} {p : K} (e : full_match c x y j p = true) :
    edgeValue c v x j p = edgeValue c v y j p := by
  simp only [full_match,Bool.and_eq_true,beq_iff_eq] at e
  obtain ⟨⟨a,f⟩,b⟩ := Option.isSome_iff_exists.mp e.1
  exact (port_value u h _ _ _ b).trans (port_value u h _ _ _ (e.2.symm.trans b)).symm

theorem address_value (u : ∀ y j, c.col y = some j → ∀ p, z y p = 1) (h : c.Fits l z v)
    {x : Fin n} {j : J} {q : Fin n × J} (e : agree c x j q = true) :
    q.2 = j ∧ mode c q.1 = mode c x ∧ edgeValue c v q.1 q.2 = edgeValue c v x j := by
  simp only [agree,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e
  obtain ⟨⟨rfl,t⟩,b⟩ := e
  refine ⟨rfl,t.symm,?_⟩
  rcases b with rfl|⟨a,b⟩
  · rfl
  funext p
  fin_cases p
  · exact (same_value u h a).symm
  · exact (same_value u h b).symm

#print axioms address_value

end MIPStar.Connes.Wire
