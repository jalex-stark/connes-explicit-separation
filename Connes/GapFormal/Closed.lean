import Connes.GapFormal.AffinePower
import Connes.GapFormal.TerminalScore

/-! Dinur/paper/squaremeasure.tex. The actual deterministic predicate compares
whole characters. The residual masks are used in the proof only (sec:square). -/
noncomputable section
namespace MIPStar.GapFormal.Affine

section
open MIPStar.Connes.Dinur BridgeJoin BridgePath
open scoped Classical
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096

variable {H L A B C : Type} {m K n : ℕ} [NeZero K]

/-- Row entries in order. The bottom row uses the coordinate on the label space as its mask. The
fourth row and column do not test the character. -/
def leftView (x : Row H L) (y : Col H) (s : Pair m) (v : Bits m) : Bool :=
  match x,y with
  | .inl (.inr _), _ | _, .inl (.inr _) => false
  | _, .inr false => (dot m).bit v s.1
  | _, .inr true => (dot m).bit v s.2
  | _, .inl (.inl _) => (dot m).bit v s.1 ^^ (dot m).bit v s.2

/-- Column entries. The last sign is the quadratic twist on the isotropic label space, using the
same parameterization as the path estimate. -/
def rightView (W : Family m K n) (x : Row H (Labels K)) (y : Col H)
    (s : Pair m) (v : Bits m) : Bool :=
  match x,y with
  | .inl (.inr _), _ | _, .inl (.inr _) => false
  | .inl (.inl false), _ => (dot m).bit v s.1
  | .inl (.inl true), _ => (dot m).bit v s.2
  | .inr z, col =>
    let u := W.charts.geometry.left z v
    let w := W.charts.geometry.right z v
    let p := (dot m).bit u s.1 ^^ (dot m).bit w s.2
    match col with
    | .inl _ => (dot m).bit u w ^^ p
    | .inr _ => p

/-- Refine the whole-character equality by an arbitrary second comparison and any extra tests. -/
def refineSquare (W : Family m K n) (l : A → Pair m) (r : B → Pair m)
    (T : Trial (Row H (Labels K)) (Col H) A B C) :
    Trial (Row H (Labels K)) (Col H) A B ((Bits m → Bool) × C) where
  left x y a := (leftView x y (l a), T.left x y a)
  right x y b := (rightView W x y (r b), T.right x y b)
  extra := T.extra

variable [DecidableEq ((Bits m → Bool) × C)] (W : Family m K n) (l : A → Pair m) (r : B → Pair m)
    (T : Trial (Row H (Labels K)) (Col H) A B C)

/-- Split equality of the paired views into the character comparison and the old test. -/
lemma view_test {x y a b} (h : (refineSquare W l r T).bad x y a b = false) :
    leftView x y (l a) = rightView W x y (r b) ∧ T.left x y a = T.right x y b := by
  simpa only [Trial.bad, refineSquare, decide_eq_false_iff_not, ne_eq, not_not,
    Prod.mk.injEq] using h

/-- Both paths can use the refined equality even when it also compares a complete old answer. -/
theorem view_agrees :
    Agrees (W.charts.geometry.sample (gridOf l r))
      ((roles H (Labels K)).tests (refineSquare W l r T).bad) := by
  constructor
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r1) (y:=c1) h).1 (W.charts.geometry.u z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r1) (y:=c2) h).1 (W.charts.geometry.u z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r1) (y:=c3) h).1 (W.charts.geometry.u z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r2) (y:=c1) h).1 (W.charts.geometry.w z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r2) (y:=c2) h).1 (W.charts.geometry.w z)
  · intro a b h z
    exact congrFun (view_test W l r T (x:=r2) (y:=c3) h).1 (W.charts.geometry.w z)
  · intro z a b h v
    exact congrFun (view_test W l r T (x:=r3 z) (y:=c1) h).1 (W.charts.geometry.embed z v)
  · intro z a b h v
    exact congrFun (view_test W l r T (x:=r3 z) (y:=c2) h).1 (W.charts.geometry.embed z v)
  · intro z a b h v
    exact congrFun (view_test W l r T (x:=r3 z) (y:=c3) h).1 (W.charts.geometry.embed z v)

end

/-! Dinur/paper/data.tex. The concrete three-role trial uses two local
answers, ordered by the other player's first two possible roles (sec:usesquare). -/
section
open MIPStar.Connes.Dinur BridgePath BridgeJoin
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {m K n : ℕ} {U V : Type}

/-- Full pair of character outcomes and the two old answers needed by this prompt. -/
abbrev FinalOut (m : ℕ) (U : Type) := Pair m × U × U

/-- The left input to cell 11 is b, to 12 is a, to 21 is d and to 22 is c. -/
def dataLeft (s : Pair m) (col : Bool) := if col then s.1 else s.2

/-- The right input to 11 and 12 is the second string. Cells 21 and 22 use the first string. -/
def dataRight (s : Pair m) (row : Bool) := if row then s.1 else s.2

/-- Select the component of the terminal reply indexed by the opposite ordinary role. -/
def pick (a : U × U) (i : Bool) : U := if i then a.2 else a.1

variable (old : Bits m → Bits m → U → V → Bool)

/-- Extra data tests without the character comparison. -/
def dataTrial : Trial (Row Empty (Labels K)) (Col Empty) (FinalOut m U) (FinalOut m V) Unit where
  left _ _ _ := ()
  right _ _ _ := ()
  extra x y a b := match x, y with
    | .inl (.inl i), .inr j =>
      old (dataLeft a.1 j) (dataRight b.1 i) (pick a.2 j) (pick b.2 i)
    | _, _ => true

variable [NeZero K] (W : Family m K n)

/-- Full deterministic terminal trial, including all data tests. -/
def terminalTrial := refineSquare W Prod.fst Prod.fst (dataTrial old)

variable [Fintype U] [Fintype V]

omit [Fintype U] [Fintype V] in
/-- Uniformity of the old inputs in every step of the schedule. -/
theorem uniform_law (x y : Bits m) : (freeGame old).μ x y = unif x * unif y := by
  rw [Game.μ,free_total,div_one]
  rfl

/-- Match the four concrete cells to the old-value test. -/
def terminalData :
    DataChecks (freeGame old) Prod.fst Prod.fst
      ((terminalTrial old W).extra r1 c1) ((terminalTrial old W).extra r1 c2)
      ((terminalTrial old W).extra r2 c1) ((terminalTrial old W).extra r2 c2) :=
  ⟨fun a => a.2.1,fun a => a.2.2,fun a => a.2.1,fun a => a.2.2,
    fun b => b.2.1,fun b => b.2.1,fun b => b.2.2,fun b => b.2.2,rfl,rfl,rfl,rfl⟩

variable {b h j r t : ℕ} {v : ℝ}

/-- Actual game score bound for the last row, before choosing a finite code. -/
theorem terminal_prices (hn : 0 < n) (hq : (freeGame old).qValue ≤ v)
    (hv : 0 ≤ v) (hu : v ≤ 0.000317)
    (hc : (Rates.bits b b h j r 2 t 1).endPrice (bias K n) v ≤ 0.964607) :
    Prices b h j r 2 (depth t r) (depth 1 2) (terminalTrial old W) 0.495 := by
  intro s hs
  rcases le_or_gt s 0 with he|he
  · exact he.trans (by norm_num)
  obtain ⟨p,hsp,hp,hb⟩ := terminal_score W hn (roles Empty (Labels K))
    (fit _ _ _ _ _ _ _ _) Prod.fst Prod.fst (freeGame old) hq (uniform_law old) hv
    (hu.trans_lt (by norm_num)) (view_agrees W _ _ (dataTrial old)) (terminalData old W) hs he
  exact (terminal_cap he hsp hp hv hc hu hb).le

end

/-! Dinur/paper/hybrid.tex. Explicit role inputs and answer readouts.
The auxiliary output alphabet can be the larger of the two old alphabets (sec:usesquare). -/
section
open MIPStar.Connes.Dinur BridgePath BridgeJoin BridgeHybrid
open scoped Classical
set_option maxHeartbeats 1500000

/-- Disjoint halves of the first register, in increasing coordinate order. -/
def halves (m : ℕ) : Bits (m+m) ≃ Bits m × Bits m where
  toFun x := (fun i => x (Fin.castAdd m i),fun i => x (Fin.natAdd m i))
  invFun z := Fin.append z.1 z.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))

/-- Store one old answer per player. The decoders are applied according to the prompt, so either
alphabet may use the entire capacity. -/
structure Reader (D U V : Type) where
  left : D → U
  right : D → V
  sendL : U → D
  sendR : V → D
  readL : ∀ u, left (sendL u) = u
  readR : ∀ v, right (sendR v) = v

variable {U V D C : Type} {m K n : ℕ}

/-- Sufficient capacity for either old answer, with an explicit finite alphabet. -/
theorem reader_exists [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D),
      Fintype.card D = max (Fintype.card U) (Fintype.card V) ∧ Nonempty (Reader D U V) := by
  let q := max (Fintype.card U) (Fintype.card V)
  have h₁ : Fintype.card U ≤ q := le_max_left _ _
  have h₂ : Fintype.card V ≤ q := le_max_right _ _
  have hn := Fintype.card_pos.trans_le h₁
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (h₁.trans_eq (Fintype.card_fin q).symm)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (h₂.trans_eq (Fintype.card_fin q).symm)
  exact ⟨Fin q,inferInstance,⟨⟨0,hn⟩⟩,Fintype.card_fin q,⟨⟨Function.invFun f,Function.invFun g,
    f,g,Function.leftInverse_invFun f.injective,Function.leftInverse_invFun g.injective⟩⟩⟩

/-- Two square registers together with the auxiliary answer for a closed trial. -/
abbrev ClosedOut (m : ℕ) (D : Type) := Pair (m+m) × D

/-- The whole hybrid readout used by the existing consistency estimate. -/
def hybridBoard (P : Reader D U V) (f : Bits m → Bits m → U → C)
    (g : Bits m → Bits m → V → C) :
    Closed (ClosedOut m D) (ClosedOut m D) (Bits m) (Bits m) U V (Bits (m+m)) (Bits (m+m)) C where
  first s := (halves m s).1
  last t := (halves m t).2
  row1 a := (a.1.1,P.left a.2)
  col1 b := (b.1.1,P.left b.2)
  row2 a := (a.1.2,P.right a.2)
  col2 b := (b.1.2,P.right b.2)
  row4 a := ((halves m a.1.1).1,(halves m a.1.1).2,P.left a.2)
  col4 b := ((halves m b.1.1).1,(halves m b.1.1).2,P.right b.2)
  left := f
  right := g

/-- Disjoint tags for cells 11, 22, 41, 24 and 44. -/
abbrev HybridTag (m : ℕ) (U V C : Type) :=
  Option ((Bits (m+m) × U) ⊕ (Bits (m+m) × V) ⊕ (Bits m × U) ⊕
    (Bits m × V) ⊕ (Bits m × Bits m × C))

variable [DecidableEq C] (P : Reader D U V)
    (f : Bits m → Bits m → U → C) (g : Bits m → Bits m → V → C)

/-- Extra equality at each hybrid edge, including comparison on local copies of both old inputs
in cell 44. -/
def hybridTrial : Trial (Row Unit (Labels K)) (Col Unit) (ClosedOut m D) (ClosedOut m D)
    (HybridTag m U V C) where
  left x y a :=
    let E := hybridBoard P f g
    match x,y with
    | .inl (.inl false),.inr false => some (.inl (E.row1 a))
    | .inl (.inl true),.inr true => some (.inr (.inl (E.row2 a)))
    | .inl (.inr _),.inr false => some (.inr (.inr (.inl (E.hybrid.l4 a))))
    | .inl (.inl true),.inl (.inr _) => some (.inr (.inr (.inr (.inl (E.hybrid.copy2 a)))))
    | .inl (.inr _),.inl (.inr _) => some (.inr (.inr (.inr (.inr (E.left44 a)))))
    | _,_ => none
  right x y b :=
    let E := hybridBoard P f g
    match x,y with
    | .inl (.inl false),.inr false => some (.inl (E.col1 b))
    | .inl (.inl true),.inr true => some (.inr (.inl (E.col2 b)))
    | .inl (.inr _),.inr false => some (.inr (.inr (.inl (E.hybrid.copy1 b))))
    | .inl (.inl true),.inl (.inr _) => some (.inr (.inr (.inr (.inl (E.hybrid.r4 b)))))
    | .inl (.inr _),.inl (.inr _) => some (.inr (.inr (.inr (.inr (E.right44 b)))))
    | _,_ => none
  extra _ _ _ _ := true

/-- Full four-role comparison game. -/
abbrev closedTrial [NeZero K] (W : Family (m+m) K n) :=
  refineSquare W Prod.fst Prod.fst (hybridTrial P f g)

end

/-! Dinur/paper/hybrid.tex and segment.tex. Discharge the old-input
identifications and hybrid checks on the actual four-role comparison table (sec:usesquare). -/
section
open MIPStar.Connes.Dinur BridgePath BridgeJoin BridgeHybrid BridgeClosed
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {D U V C : Type} [DecidableEq U] [DecidableEq V] [DecidableEq C] {m K n : ℕ} [NeZero K]
    (P : Reader D U V) (f : Bits m → Bits m → U → C) (g : Bits m → Bits m → V → C)
    (W : Family (m+m) K n)
    [DecidableEq ((Bits (m+m) → Bool) × HybridTag m U V C)]

/-- The actual tag equality implies each of the five consistency checks. -/
theorem closed_checks :
    let E := hybridBoard P f g
    let bad := (closedTrial P f g W).bad
    E.hybrid.Checks (bad r1 c1) (bad r2 c2) (bad (r4 ()) c1) (bad r2 (c4 ()))
      (bad (r4 ()) (c4 ())) := by
  let E := hybridBoard P f g
  let T := hybridTrial (K:=K) P f g
  let bad := (closedTrial P f g W).bad
  have pass {x y a b} (h : bad x y a b = false) : T.left x y a = T.right x y b :=
    (view_test W Prod.fst Prod.fst T (x:=x) (y:=y) (a:=a) (b:=b) h).2
  refine E.checks.mono ?_ ?_ ?_ ?_ ?_
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.row1 a = E.col1 b := Sum.inl.inj (Option.some.inj (pass h'))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.row2 a = E.col2 b := Sum.inl.inj (Sum.inr.inj (Option.some.inj (pass h')))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.hybrid.l4 a = E.hybrid.copy1 b :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (pass h'))))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.hybrid.copy2 a = E.hybrid.r4 b :=
      Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (pass h')))))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)
  · intro a b h
    apply Bool.eq_true_of_not_eq_false
    intro h'
    have he : E.left44 a = E.right44 b :=
      Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj (pass h')))))
    exact Bool.false_ne_true ((mismatch_false.mpr he).symm.trans h)

variable [Fintype D] [Fintype U] [Fintype V] (old : Bits m → Bits m → U → V → Bool)
    {b h j r t : ℕ} {v : ℝ}

/-- Match the half-string simulation on the first path exactly. -/
def closed_match (K : ℕ) (cmp : ∀ x y a b, old x y a b = true ↔ f x y a = g x y b) :
    Matches (hybridBoard P f g) (freeGame old) (gridOf (K:=K) Prod.fst Prod.fst) (dot (m+m)) :=
  Matches.ofHalves (halves m) (fun _ => rfl) (fun _ => rfl) (uniform_law old) cmp
    (dot_symm _) (dot_inj _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- Closed bound on the concrete verifier with no game-theoretic premises beyond the old finite
value and its comparison representation. -/
theorem closed_prices (hn : 0 < n)
    (cmp : ∀ x y a b, old x y a b = true ↔ f x y a = g x y b)
    (hq : (freeGame old).qValue ≤ v) (hu : v < 1) :
    let z := (Rates.bits b b h j r 2 t 2).closedPrice (bias K n)
    Prices b h j r 2 (depth t r) (depth 2 2) (closedTrial P f g W)
      (z^2 / (1-v+z^2)) := by
  intro z s hs
  exact closed_score W hn (roles Unit _) (r4 ()) (c4 ()) (fit_closed _ b h j r t)
    (hybridBoard P f g) (freeGame old) (gridOf Prod.fst Prod.fst)
    (closed_match P f g old K cmp) hq hu (view_agrees W _ _ (hybridTrial P f g))
    (closed_checks P f g W) hs

end

end MIPStar.GapFormal.Affine
