import Connes.GapFormal.EncodingBlocks

/-! costpacked.tex. Square summaries are affine functions of the two characters (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Encoding

section
open Finset Circuit Feed First
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

section
variable {u : X → Raw F} {v : Y → Raw F}

section

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Express disagreement on a square tile by a single comparison. -/
lemma tile {s : X → Board F} {t : Y → Board F} (h : View a s) (k : View b t) :
    Match a b (Tile.disagree s t) := by
  refine check Width.board (by decide) h k ?_
  simp only [Tile.disagree,decide_eq_false_iff_not,not_not,implies_true]

omit [CharP F 2] [Algebra (ZMod 2) F] [Fintype F] in
/-- Read the fused character from the first row. -/
lemma fused (h : View a (fun x => (u x).1.1)) :
    View a (fun x => Tile.fuse (u x).1.1) :=
  h.fst.add h.snd

/-- Read the joint character of the chosen plane. -/
lemma column (i : Incidence.Label) (g : View b (fun y => (v y).1.1)) :
    View b (fun y => (w.G.plane w.p i).joint (v y).1.1) :=
  g.linear (w.G.plane w.p i).joint

/-- Read the last square summary from its two character components. -/
lemma last (i : Incidence.Label) (g : View b (fun y => (v y).1.1)) :
    View b (fun y => (w.G.plane w.p i).offset + (w.G.plane w.p i).joint (v y).1.1) :=
  (View.const _).add (column w i g)

end

/-! All tests against the merged row and the middle row (sec:packed). -/

/-- Mismatch predicate for the two orientations of the tableau. -/
def test := Tableau.bad (face w false) (face w true) w.G w.p

/-- Represent all tests with the first role on the left. -/
lemma top (k : BKey) (h : FirstRow w true a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w .one k (u x) (v y)) := by
  cases k with
  | one =>
    have p : test w .one .one = Panel.test11 (face w false) (face w true) := rfl
    rw [p]
    exact eleven w (v:=v) h g
  | two => exact tile h.1.snd (View.fst g)
  | three j => exact tile (fused (u:=u) h.1) (View.fst g)
  | ask => exact (data w true (u:=v) g h).flip
  | mirror => exact trivial_match
  | ref j => exact trivial_match

/-- Represent all tests with the second role on the left. -/
lemma middle (k : BKey) (h : View a (fun x => (u x).1.1)) (g : Ready w false k b v) :
    Match a b (fun x y => test w .two k (u x) (v y)) := by
  cases k with
  | one => exact tile h.fst g.1.snd
  | two => exact trivial_match
  | three j => exact tile (fused (u:=u) h) (View.snd g)
  | ask => exact trivial_match
  | mirror => exact trivial_match
  | ref j => exact block w false j (u:=u) (v:=v) h g

/-! Third-row incidence and joint checks. -/

/-- Represent all tests with a third role on the left (sec:packed). -/
lemma bottom (i : Incidence.Label) (k : BKey) (h : View a (fun x => (u x).1.1))
    (g : Ready w false k b v) :
    Match a b (fun x y => test w (.three i) k (u x) (v y)) := by
  cases k with
  | one => exact tile h.fst (column w i (v:=v) g.1)
  | two => exact tile h.snd (column w i (v:=v) g)
  | three j => exact tile (fused (u:=u) h) (last w i (v:=v) g)
  | ask => exact trivial_match
  | mirror => exact trivial_match
  | ref j => exact trivial_match

/-- Represent all tests with the joint role on the left (sec:packed). -/
lemma ask (k : BKey) (h : Joint a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w .ask k (u x) (v y)) := by
  cases k with
  | one => exact data w false (v:=v) h g
  | two => exact trivial_match
  | three j => exact trivial_match
  | ask => exact trivial_match
  | mirror =>
    have p : test w .ask .mirror = Panel.testM (face w false) := rfl
    rw [p]
    exact reflect w false (v:=v) h g
  | ref j =>
    have p : test w .ask (.ref j) = Panel.testJ (face w false) j := rfl
    rw [p]
    exact tag w false j (v:=v) h g

/-! Mirror and reference rows, then every ordered pair (sec:packed). -/

/-- Represent all tests with the mirror role on the left. -/
lemma echo (k : BKey) (h : View a (fun x => (u x).1.2)) (g : Ready w false k b v) :
    Match a b (fun x y => test w .mirror k (u x) (v y)) := by
  cases k with
  | ask =>
    have p : test w .mirror .ask = (fun a b => Panel.testM (face w true) b a) := rfl
    rw [p]
    exact (reflect w true (u:=v) (v:=u) g h).flip
  | _ => exact trivial_match

/-- Represent all tests with a reference role on the left. -/
lemma ref (i : Fin 3) (k : BKey) (h : RefRow w true i a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w (.ref i) k (u x) (v y)) := by
  cases k with
  | two =>
    have p : test w (.ref i) .two = (fun a b => Panel.testX (face w true) i b a) := rfl
    rw [p]
    exact (block w true i (u:=v) g h).flip
  | ask =>
    have p : test w (.ref i) .ask = (fun a b => Panel.testJ (face w true) i b a) := rfl
    rw [p]
    exact (tag w true i (u:=v) g h).flip
  | _ => exact trivial_match

/-- Both endpoints compute their own leaf of exactly the test selected on this pair. -/
theorem paired (j : AKey) (k : BKey) (h : Ready w true j a u) (g : Ready w false k b v) :
    Match a b (fun x y => test w j k (u x) (v y)) := by
  cases j with
  | one => exact top w k (u:=u) h g
  | two => exact middle w k (u:=u) h g
  | three i => exact bottom w i k (u:=u) h g
  | ask => exact ask w k (u:=u) h g
  | mirror => exact echo w k (u:=u) h g
  | ref i => exact ref w i k (u:=u) h g

end

/-! Storage over the full quadratic address grid (sec:packed). -/
open Lists (Row Rows Cell cells)
open Second (Point)

variable (i : Side) (k : Point K → Role L)

/-- The total cost over the address grid fits the local allowance. -/
def Within : Prop := ∑ t, Second.cost (k t) ≤ Second.budget

/-- A single local bank, including the case of a locally overfull address. -/
structure Store where
  input : Input F (Book F K) cells
  showAt : Within k → ∀ t, Ready w i (k t) input.bank (fun z => z t)

omit [Field K] in
/-- Convert a cost bound per slot into a bound on the total stored cells. -/
lemma fits (h : Within k) : ∑ t, Second.cost (k t) * 65536 ≤ cells := by
  rw [← sum_mul]
  unfold Within at h
  refine (Nat.mul_le_mul_right 65536 h).trans ?_
  decide

variable {w}

/-- Construct the book input for the entire address grid. -/
lemma load_book (s : w.d = switches w.e) : Nonempty (Store w i k) := by
  by_cases h : Within k
  · have e (t : Point K) := per_role w i s (k t)
    unfold Fits at e
    choose l g using e
    let d := Input.array l
    refine ⟨⟨⟨d.bank,d.legal,d.count.trans (fits k h)⟩,fun _ t => ?_⟩⟩
    exact g t (Input.array_at l d.has t)
  · let p : Book F K → Empty → F := fun _ _ => 0
    have j : Function.Surjective p := fun _ => ⟨0,funext fun u => u.elim⟩
    refine ⟨⟨project (Input.free Empty) p j ?_,fun k => (h k).elim⟩⟩
    simp

end

/-! All pointwise equalities share one row of the final record (sec:packed). -/
open Finset Circuit Feed
open First hiding Record
open First.Slot (Control Side Prompt)
open Tableau (Role AKey BKey)
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F K X Y L : Type} [Field F] {a : Bank F X} {b : Bank F Y}
open Lists (Row Rows Cell cells)
open Second (Point)
open SumTest (Record Cubic)

/-- The first of seven rows, expressed on legal inputs. -/
def Summary (a : Bank F X) (b : Bank F Y) (p : X → Y → Prop) :=
  ∃ u : X → Record F, ∃ v : Y → Record F, View a u ∧ View b v ∧
    ∀ x y, p x y ↔ u x = v y

/-- Assign distinct positions to a finite set that fits the available cells. -/
def place {I : Type} [Fintype I] (h : Fintype.card I ≤ cells) : I ↪ Cell :=
  (Fintype.equivFin I).toEmbedding.trans (Fin.castLEEmb h)

/-- Combine all local comparisons into a single equality of summary rows. -/
lemma assemble {D : Type} [Fintype D] {q : D → X → Y → Bool}
    (n : Fintype.card (D × Lane) ≤ cells) (h : ∀ d, Match a b (q d)) :
    Summary a b (fun x y => ∀ d, q d x y = false) := by
  unfold Match at h
  choose f g l r t using h
  let m (x : X) (i : D × Lane) := f i.1 x i.2
  let w (y : Y) (i : D × Lane) := g i.1 y i.2
  refine ⟨fun x => pad (place n) (m x),fun y => pad (place n) (w y),?_,?_,?_⟩
  · exact pad_seen (place n) fun i => ((l i.1).atIndex i.2).seen
  · exact pad_seen (place n) fun i => ((r i.1).atIndex i.2).seen
  intro x y
  rw [equal]
  exact ⟨fun e => funext fun i => congrFun ((t i.1 x y).mp (e i.1)) i.2,
    fun e i => (t i x y).mpr (funext fun j => congrFun e (i,j))⟩

/-! Allocate cells and recover a preimage on legal records (sec:packed). -/
section
variable (l : Input F X cells) (m : Input F Y cells)

section

/-- Allocate distinct cells to the bank coordinates. -/
def loc : l.bank.I ↪ Cell := place l.count

/-- Write the bank entries to their allocated cells and zero the rest. -/
def pack (x : X) : Record F := pad (loc l) (l.bank.val x)

/-- Extract the bank entries from an arbitrary record. -/
def crop (v : Record F) := v ∘ loc l

/-- Reading an encoded record recovers every bank entry. -/
lemma cropped (x : X) : crop l (pack l x) = l.bank.val x :=
  funext fun i => padded _ _ i

/-- Choose the three sets of local legality checks supplied by the input. -/
def laws : Rules F l.bank.I l.bank.I := l.legal.choose

/-- Legal bank entries are exactly those obtained from some input. -/
lemma legal (v : Record F) :
    (laws l).Holds (crop l v) ↔ ∃ x, crop l v = l.bank.val x :=
  l.legal.choose_spec _

/-- An encoded record passes the local checks. -/
lemma honest (x : X) : (laws l).Holds (crop l (pack l x)) :=
  (legal l _).mpr ⟨x,cropped l x⟩

variable [Nonempty X]

/-- Inactive fields of a raw answer need not be unique. Recover any legal preimage. -/
def decode (v : Record F) : X :=
  if h : (laws l).Holds (crop l v) then ((legal l v).mp h).choose else Classical.arbitrary X

/-- On legal records the chosen decoder recovers all bank entries. -/
lemma decoded (v : Record F) (h : (laws l).Holds (crop l v)) :
    crop l v = l.bank.val (decode l v) := by
  rw [decode,dif_pos h]
  exact ((legal l v).mp h).choose_spec

end

/-! Pad all three local residuals and preserve the cubic restriction (sec:packed). -/

/-- The three padded residuals vanish exactly when all active cells are legal. -/
def residual (u : Record F) (k : Fin 3) : Record F :=
  pad (loc l) (fun i => (laws l).err i k (crop l u))

/-- The three padded residuals vanish exactly on legal records. -/
lemma residual_iff (u : Record F) :
    residual l u = 0 ↔ (laws l).Holds (crop l u) := by
  constructor
  · intro h i k
    exact (padded (loc l) (fun j => (laws l).err j k (crop l u)) i).symm.trans
      (congrFun (congrFun h k) (loc l i))
  intro h
  funext k j
  by_cases e : ∃ i, loc l i = j
  · obtain ⟨i,rfl⟩ := e
    exact (padded (loc l) _ i).trans (h i k)
  · exact exterior (loc l) _ j e

/-- Each coordinate of each residual has degree at most three. -/
lemma residual_cubic (k : Fin 3) (j : Cell) : Cubic (fun u => residual l u k j) := by
  by_cases e : ∃ i, loc l i = j
  · obtain ⟨i,rfl⟩ := e
    simp only [residual,padded]
    exact (laws l).safe i k (loc l)
  · have g : (fun u => residual l u k j) = fun _ => 0 :=
      funext fun _ => exterior _ _ _ e
    rw [g]
    exact Cubic.const 0

/-! Interpret a legal summary on the whole record space (sec:packed). -/

/-- A cubic expression for the summary, specified on the entire lawful image. -/
structure Lift (u : X → Record F) where
  read : Record F → Record F
  safe : ∀ j, Cubic (fun r => read r j)
  agree : ∀ r x, crop l r = l.bank.val x → read r = u x

/-- Extend the bank summary to an operation on full records. -/
lemma realize {u : X → Record F} (h : View l.bank u) : Nonempty (Lift l u) := by
  have g (i : Cell) := (h.atIndex i).seen
  unfold Seen at g
  choose f s k using g
  refine ⟨⟨fun r j => f j (crop l r),fun j => s j (loc l),?_⟩⟩
  intro r x p
  exact funext fun j => (congrArg (f j) p).trans (k j x)

variable {l} {u : X → Record F} (s : Lift l u)

/-- Reading a packed input reproduces the specified summary. -/
lemma Lift.honest (x : X) : s.read (pack l x) = u x :=
  s.agree _ _ (cropped l x)

/-- On a legal record the extended operation computes the decoded summary. -/
lemma Lift.correct [Nonempty X] (r : Record F) (h : residual l r = 0) :
    s.read r = u (decode l r) :=
  s.agree _ _ (decoded l r ((residual_iff l r).mp h))

end

/-! One summary and three residuals per endpoint (sec:packed). -/
section

/-- One summary position and two groups of three residual positions. -/
abbrev Track := Unit ⊕ (Fin 3 ⊕ Fin 3)

/-- Enumerate the seven positions by finite indices. -/
def order : Fin 7 ≃ Track := Fintype.equivOfCardEq (by
  simp only [Track,Fintype.card_fin,Fintype.card_sum,Fintype.card_unit])

/-- Three residual rows for one player. -/
abbrev Trio (F : Type) := Fin 3 → Record F

/-- Select the summary or one of the two triples of residuals. -/
def rows (s : Record F) (l r : Trio F) (i : Track) : Record F :=
  Sum.elim (fun _ => s) (Sum.elim l r) i

/-- Index the row bundle by the original cell and one of seven tags. -/
def seven (s : Record F) (l r : Trio F) : Rows F :=
  fun j => rows s l r (order j.2) j.1

omit [Field F] in
/-- Equality of the seven rows detects equality of all three components. -/
lemma same {s t : Record F} {l r m n : Trio F} :
    seven s l r = seven t m n ↔ s = t ∧ l = m ∧ r = n := by
  constructor
  · intro h
    have e (i : Track) : rows s l r i = rows t m n i := by
      obtain ⟨j,rfl⟩ := order.surjective i
      exact funext fun c => congrFun h (c,j)
    exact ⟨e (.inl ()),funext fun i => e (.inr (.inl i)),
      funext fun i => e (.inr (.inr i))⟩
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/-- Every output coordinate has degree at most three. -/
def Safe (f : Record F → Rows F) := ∀ i, Cubic (fun v => f v i)

/-- Assembling the seven rows preserves the coordinate degree bound. -/
lemma safe {s : Record F → Record F} {l r : Record F → Trio F}
    (h : ∀ j, Cubic (fun v => s v j))
    (a : ∀ i j, Cubic (fun v => l v i j))
    (b : ∀ i j, Cubic (fun v => r v i j)) :
    Safe (fun v => seven (s v) (l v) (r v)) := by
  rintro ⟨c,k⟩
  change Cubic (fun v => rows (s v) (l v) (r v) (order k) c)
  rcases order k with _|i|j
  · exact h c
  · exact a i c
  · exact b j c

end

/-! Exact completeness and detection of every rejected decoded pair (sec:packed). -/
section
variable (l : Input F X cells) (m : Input F Y cells)
variable [Nonempty X] [Nonempty Y] (p : X → Y → Prop)

/-- One pair of addresses, with decoding fixed independently of that pair. -/
structure Agreement where
  A : Record F → Rows F
  B : Record F → Rows F
  ca : Safe A
  cb : Safe B
  yes : ∀ x y, p x y → A (pack l x) = B (pack m y)
  check : ∀ u v, A u = B v → p (decode l u) (decode m v)

/-- Overfull pairs have all seven discrepancies identically zero. -/
def blank (h : ∀ x y, p x y) : Agreement l m p where
  A _ := 0
  B _ := 0
  ca _ := Cubic.const 0
  cb _ := Cubic.const 0
  yes _ _ _ := rfl
  check _ _ _ := h _ _

/-- Enforce the summary and both sets of legality checks by seven cubic rows. -/
lemma enforce (h : Summary l.bank m.bank p) : Nonempty (Agreement l m p) := by
  obtain ⟨u,v,g,k,t⟩ := h
  obtain ⟨s⟩ := realize l g
  obtain ⟨r⟩ := realize m k
  refine ⟨⟨fun x => seven (s.read x) (residual l x) 0,
    fun y => seven (r.read y) 0 (residual m y),
    safe s.safe (residual_cubic l) (fun _ _ => Cubic.const 0),
    safe r.safe (fun _ _ => Cubic.const 0) (residual_cubic m),?_,?_⟩⟩
  · intro x y e
    exact same.mpr ⟨(s.honest x).trans (((t x y).mp e).trans (r.honest y).symm),
      (residual_iff l _).mpr (honest _ _),((residual_iff m _).mpr (honest _ _)).symm⟩
  intro x y e
  obtain ⟨d,f,j⟩ := same.mp e
  exact (t _ _).mpr ((s.correct x f).symm.trans (d.trans (r.correct y j.symm)))

end

/-! Identify every test in the full power before exceptions (sec:packed). -/
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

section
variable (x : Second.X K) (y : Second.Y K)

section

/-- Alice's role on a given grid point. -/
def left (t : Point K) : AKey := (Second.a w.h x t).1
/-- Bob's role on a given grid point. -/
def right (t : Point K) : BKey := (Second.b w.h y t).1

/-- Both local role arrays fit their budgets. -/
def active : Prop := Within (left w x) ∧ Within (right w y)

/-- The full power accepts exactly when all pointwise tests agree. -/
lemma full_iff (u v : Book F K) :
    w.complete.V x y u v = true ↔
      ∀ t, test w (left w x t) (right w y t) (u t) (v t) = false := by
  simp only [Front.complete,Second.full,Power.powered,Power.game,
    Connes.Dinur.BridgeJoin.freeGame,decide_eq_true_eq]
  apply forall_congr'
  intro t
  exact Iff.of_eq (Bool.not_eq_true' (test w (left w x t) (right w y t) (u t) (v t)))

/-- Use the full verifier on active pairs and accept the exceptional pairs. -/
lemma packed_eq (u v : Book F K) :
    w.packed.V x y u v = if active w x y then w.complete.V x y u v else true := by
  change (if Second.fitsA w.h x ∧ Second.fitsB w.h y then w.complete.V x y u v else true) = _
  by_cases h : active w x y
  · exact (if_pos h).trans (if_pos h).symm
  · exact (if_neg h).trans (if_neg h).symm

include w in
/-- The complete array of comparison coordinates fits one record. -/
lemma capacity : Fintype.card (Point K × Lane) ≤ cells := by
  have e : Fintype.card Lane = 3600*65536 := Fintype.card_fin _
  rw [Fintype.card_prod,Second.sizeP w.h,e]
  decide

end

/-! The first row detects the exact acceptance of the entire power. -/
variable (d : Store w true (left w x)) (e : Store w false (right w y))

/-- The summary equality agrees with acceptance of the full power on active pairs (sec:packed). -/
lemma accepted (h : active w x y) :
    Summary d.input.bank e.input.bank (fun u v => w.complete.V x y u v = true) := by
  have t (i : Point K) := paired w (left w x i) (right w y i)
    (d.showAt h.1 i) (e.showAt h.2 i)
  have r := assemble (q:=fun i (u v : Book F K) =>
    test w (left w x i) (right w y i) (u i) (v i))
    (capacity w) t
  obtain ⟨m,n,g,j,k⟩ := r
  exact ⟨m,n,g,j,fun u v => (full_iff w x y u v).trans (k u v)⟩

/-! Both addresses and the exact seven rows, including exceptions. -/

/-- Packing preserves acceptance by the full verifier (sec:packed). -/
lemma allow (u v : Book F K) (h : w.complete.V x y u v = true) :
    w.packed.V x y u v = true := by
  rw [packed_eq,h,ite_self]

/-- Every ordered pair is checked by cubic rows on its fixed two local layouts (sec:packed). -/
theorem compare_books :
    Nonempty (Agreement d.input e.input (fun u v => w.packed.V x y u v = true)) := by
  by_cases h : active w x y
  · apply enforce
    obtain ⟨f,g,l,r,t⟩ := accepted w x y d e h
    refine ⟨f,g,l,r,fun u v => ?_⟩
    change w.packed.V x y u v = true ↔ f u = g v
    rw [packed_eq,if_pos h]
    exact t u v
  · refine ⟨blank _ _ _ (fun u v => ?_)⟩
    rw [packed_eq,if_neg h]

end

/-! Fix the local encoders before constructing the comparison for a pair (sec:packed). -/
variable (s : w.d = switches w.e)

/-- Fix Alice's layout from her address alone. -/
def alice (x : Second.X K) : Store w true (left w x) :=
  Classical.choice (load_book true _ s)

/-- Fix Bob's layout from his address alone. -/
def bob (y : Second.Y K) : Store w false (right w y) :=
  Classical.choice (load_book false _ s)

/-- Choose comparison rules for the two already fixed layouts. -/
def rules (x : Second.X K) (y : Second.Y K) :
    Agreement (alice w s x).input (bob w s y).input
      (fun u v => w.packed.V x y u v = true) :=
  Classical.choice (compare_books w x y (alice w s x) (bob w s y))

/-- All complete answers can be encoded independently with identical checked rows. -/
lemma mirrors [DecidableEq F] :
    Mirrors (fun x y u v => decide ((rules w s x y).A u = (rules w s x y).B v)) := by
  obtain ⟨Z,D,_,S,l,r,f,g,h⟩ := w.honest
  refine ⟨Z,D,inferInstance,S,l,r,
    fun x a => pack (alice w s x).input (f x a),
    fun y b => pack (bob w s y).input (g y b),?_⟩
  intro x y a b k
  apply decide_eq_true
  exact (rules w s x y).yes _ _ (allow w x y _ _ (h x y a b k))

/-! Supply all assumptions of the cubic independent-address reduction. -/
open Signal (Draw)
open Connes.Dinur.BridgeJoin (reject)

/-- The actual record source for the two independent quadratic addresses (sec:packed). -/
def source [DecidableEq F] :
    Codes.Source (Second.X K) (Second.Y K) (Book F K) (Book F K) F where
  G := w.packed
  α := Draw.uniform _
  β := Draw.uniform _
  oddsX := FiniteOdds.uniform _
  oddsY := FiniteOdds.uniform _
  nz := w.total
  free := w.free
  gap := w.finite
  readX x := decode (alice w s x).input
  readY y := decode (bob w s y).input
  A x y := (rules w s x y).A
  B x y := (rules w s x y).B
  ca x y := (rules w s x y).ca
  cb x y := (rules w s x y).cb
  loss x y u v h j := by
    have k := (rules w s x y).check u v j
    unfold reject at h
    rw [k] at h
    contradiction
  perfect := mirrors w s

include w in
/-- The two address spaces and the record alphabet meet the size bounds (sec:packed). -/
lemma widths : Wire.Sizes (Second.X K) (Second.Y K) F :=
  ⟨(Second.sizeX w.h).le,(Second.sizeY w.h).le,w.G.q⟩

end MIPStar.GapFormal.ScalePrice.Encoding
