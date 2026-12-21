import Connes.GapFormal.WiringTerms

/-! costcircuit.tex. Eight weighted terms and two final selector products (sec:packing). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wiring
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F X I : Type} [Field F] {a b : Bank F X}

section
variable [Fintype F] [CharP F 2] (r : Root F)

section
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable {y : X → F} {w : X → First.Weight F}

/-- Require both weighted payload values to be available. -/
def Outputs (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (w : X → First.Weight F) (z : X → V F) (y : X → F) :=
  ∀ d, Seen a (fun x => payload r e c d (p x) (w x) (z x) (y x))

/-- Compute one payload from four weighted terms and the selector. -/
lemma one_output (h : Terms a r e c p z y) (k : View a w)
    (m : Seen a (fun x => mark (w x).1 (z x))) (d : Bool) :
    Can a (5*4) (fun b =>
      Seen b (fun x => payload r e c d (p x) (w x) (z x) (y x))) := by
  let f i x := (w x).2 i
  let g i x := First.terms r e c d (p x) (z x) (y x) i
  have u := Seen.products r (u:=f) (v:=g) (fun i => (k.snd.atIndex i).seen) (h d)
  rw [show Fintype.card First.Index = 4 by simp [First.Index]] at u
  exact u.seq (n:=4) fun b l t => (m.mono l).mul r
    (Seen.sum (u:=fun i x => f i x * g i x) t)

/-- Compute both payloads using ten field products. -/
lemma both_outputs (h : Terms a r e c p z y) (k : View a w)
    (m : Seen a (fun x => mark (w x).1 (z x))) :
    Can a (10*4) (fun b => Outputs b r e c p w z y) := by
  have u := Can.each (R:=fun d b => Seen b
    (fun x => payload r e c d (p x) (w x) (z x) (y x))) (one_output r e c h k m)
  rw [Fintype.card_bool] at u
  exact u

/-! Both weighted H values from raw data for the 11 comparison (sec:packing). -/

/-- Preserve both payload outputs after adding cells. -/
lemma Outputs.mono (h : Outputs a r e c p w z y) (l : a ≤ b) :
    Outputs b r e c p w z y := fun d => (h d).mono l

/-- One four-cell interpolation table and two multiplication gates give all answer functions, so
this part fits in 29 of the allowed 64 products. -/
lemma interpolation (h : Tables a r e c p z) (k : View a w)
    (m : Seen a (fun x => mark (w x).1 (z x))) (t : Seen a y) :
    Can a (29*4) (fun b => Outputs b r e c p w z y) := by
  refine (values r t).seq (n:=26*4) ?_
  intro b l j
  refine (terms r e c (h.mono r e c l) j).seq (n:=10*4) ?_
  intro d u s
  exact both_outputs r e c s (k.mono (l.trans u)) (m.mono (l.trans u))

/-- Build both payloads with a shared grid selector and comparison tables. -/
lemma packed_values (v : ∀ i, Stored a (fun x => z x i)) (h : (pair e).Has a p)
    (k : View a w) (t : Seen a y) :
    Can a (153 + 8601*4) (fun b => Outputs b r e c p w z y) := by
  have u : View a z := View.fields fun i => (v i).seen
  refine ((compare r e c v h).pair (grid r k.fst u)).seq (n:=29*4) ?_
  exact fun _ l f => interpolation r e c f.1 (k.mono l) f.2 (t.mono l)

end

/-! Variable evaluation by Horner's rule, fixed evaluation for free (sec:packing). -/
section
open Wire (evalAt evaluate)

variable {n : ℕ} {t : X → F}

omit [Fintype F] [CharP F 2] in
/-- Express an evaluation by its constant term and the tail polynomial. -/
lemma recur (s : F) (v : Fin (n+2) → F) :
    evalAt s v = v 0 + evalAt s (Fin.tail v) * s := by
  rw [evaluate,evaluate,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul]
  rfl

omit [Fintype F] [CharP F 2] in
/-- Evaluate at a fixed field element using only linear observations. -/
lemma fixed (s : F) {v : X → Fin (n+1) → F} (k : View a v) :
    Seen a (fun x => evalAt s (v x)) := by
  simp only [evaluate]
  exact Seen.sum (u:=fun i x => v x i * s^i.val) fun i =>
    ((k.atIndex i).seen.scale _).congr fun x => mul_comm _ _

include r in
/-- Evaluate at a variable argument using Horner's recurrence. -/
lemma horner (h : Seen a t) {v : X → Fin (n+1) → F} (k : View a v) :
    Can a (n*4) (fun b => Seen b (fun x => evalAt (t x) (v x))) := by
  induction n with
  | zero =>
    refine Can.pure fun _ l => (((k.atIndex 0).seen).mono l).congr fun x => ?_
    rw [evaluate,Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one]
  | succ n ih =>
    have u : View a (fun x => Fin.tail (v x)) :=
      View.array fun i => k.atIndex i.succ
    rw [Nat.succ_mul]
    refine (ih u).seq fun b d e => ?_
    refine (e.mul r (h.mono d)).map fun c f g => ?_
    exact ((((k.atIndex 0).seen).mono (d.trans f)).add g).congr fun x => (recur ..).symm

end

/-! Stage selection paid even at inactive modes (sec:packing). -/
section
variable {m n : X → Mode} {z : X → V F} {k : X → Stage.Report F} {y : X → Answer F}

section

/-- Read the selected prefix stage with a default for other modes. -/
def stage : Mode → Step
  | .prior i => i
  | _ => 0

include r in
/-- Select one field entry by an available lookup. -/
lemma select [Fintype I] {j : X → I} (h : Lookup a j)
    {v : X → I → F} (k : View a v) :
    Can a (Fintype.card I * 4) (fun b => Seen b (fun x => v x (j x))) := by
  let f (i : I) (x : X) : F := if i = j x then 1 else 0
  have g := Seen.products r (u:=f) (v:=fun i x => v x i)
    (fun i => h (fun u => if i = u then 1 else 0)) (fun i => (k.atIndex i).seen)
  refine g.map fun _ _ t =>
    (Seen.sum (u:=fun i x => f i x * v x i) t).congr fun x => ?_
  simp [f,ite_mul]

omit [Fintype F] [CharP F 2] in
/-- Extract all chain coordinates by a linear map. -/
lemma chain (l : View a y) : View a (fun x => Slot.chain (y x)) :=
  (View.array fun i => l.atIndex (Slot.slot (.inl i))).pair
    (View.array fun j => l.atIndex (Slot.slot (.inr j)))

omit [Fintype F] [CharP F 2] in
/-- Extract the short coefficient report by a linear map. -/
lemma prev (l : View a y) : View a (fun x => Slot.report (y x)) :=
  View.array fun i => l.atIndex (Slot.front i)

include r in
/-- Select the adjacent claims and hash using three arrays of 153 entries. -/
lemma full (l : View a y) (h : Lookup a n) :
    Can a (459*4) (fun b => View b (fun x => Stage.triple (stage (n x)) (Slot.chain (y x)))) := by
  let t := Slot.chain ∘ y
  have u := select r (h.map stage) (v:=fun x i => (t x).1 i.castSucc)
    (View.array fun i => (chain l).fst.atIndex _)
  have v := select r (h.map stage) (v:=fun x i => (t x).1 i.succ)
    (View.array fun i => (chain l).fst.atIndex _)
  have w := select r (h.map stage) (chain l).snd
  exact ((u.pair v).pair w).map fun _ _ k => (k.1.1.view.pair k.1.2.view).pair k.2.view

end

/-! Prefix checksum, selected evaluation and independent hash (sec:packing). -/
variable [Algebra (ZMod 2) F]
open Wire (evalAt)
open Stage (Report checksum supply)

omit [Fintype F] in
/-- Compute the checksum using four fixed evaluations. -/
lemma checksum_seen (h : View a y) :
    Seen a (fun x => checksum r.sym (fun t => evalAt (n:=68) t (Slot.report (y x)))) :=
  Seen.sum (u:=fun i x => evalAt (n:=68) (r.sym i) (Slot.report (y x)))
    (fun i => fixed (r.sym i) (prev h))

omit [Algebra (ZMod 2) F] in
include r in
/-- Form the independent linear hash of the 69 coefficients. -/
lemma hash (l : View a y) (h : View a k) :
    Can a (69*4) (fun b => Seen b (fun x => Power.linear (k x) (Slot.report (y x)))) := by
  have g := Seen.products r (u:=fun i x => k x i) (v:=fun i x => Slot.report (y x) i)
    (fun i => (h.atIndex i).seen) (fun i => ((prev l).atIndex i).seen)
  exact g.map fun _ _ p => Seen.sum (u:=fun i x => k x i * Slot.report (y x) i) p

/-- Build the prefix triple using at most 290 field products. -/
lemma supply_seen (l : View a y) (h : View a k) (t : Lookup a m) (u : View a z) :
    Can a (290*4) (fun b =>
      View b (fun x => supply r.sym (z x (stage (m x))) (k x) (Slot.report (y x)))) := by
  have g := (select r (t.map stage) u).seq (n:=68*4) fun _ p q =>
    horner r q ((prev l).mono p)
  exact (g.pair (hash r l h)).map fun _ p q =>
    (((checksum_seen r l).mono p).view.pair q.1.view).pair q.2.view

end

/-! A multiplexer requires at most one field product per coordinate (sec:packing). -/
variable {A B : Type} [AddCommGroup A] [Module F A] [Fintype A]
    [AddCommGroup B] [Module F B] [Fintype B]
    {j : X → I} {u v : X → A} {f g : X → F} {n : ℕ}

include r in
/-- Select one of two scalars with one field product. -/
lemma scalar (h : Lookup a j) (p : I → Prop) (s : Seen a f) (t : Seen a g) :
    Can a 4 (fun b => Seen b (fun x => if p (j x) then f x else g x)) := by
  have k := h (fun i => if p i then 1 else 0)
  refine (k.mul r (s.sub t)).map fun b l z => (z.add (t.mono l)).congr ?_
  intro x
  by_cases e : p (j x) <;> simp [e]

include r in
/-- Multiply a vector by a variable scalar in field coordinates. -/
lemma scaled (w : Width F A n) (s : Seen a f) (t : View a u) :
    Can a (n*4) (fun b => View b (fun x => f x • u x)) := by
  let e := coords w
  have z := t.linear e.toLinearMap
  have k := Seen.products r (u:=fun _ : Fin n => f) (v:=fun i x => e (u x) i)
    (fun _ => s) (fun i => (z.atIndex i).seen)
  rw [Fintype.card_fin] at k
  refine k.map fun b _ h => ?_
  have q : View b (fun x => f x • e (u x)) := View.fields h
  exact (q.linear e.symm.toLinearMap).congr fun x =>
    (map_smul e.symm _ _).trans (congrArg (f x • ·) (e.symm_apply_apply _))

include r in
/-- Choose between two vectors with one product per field coordinate. -/
lemma choose (w : Width F A n) (h : Lookup a j) (p : I → Prop) (s : View a u) (t : View a v) :
    Can a (n*4) (fun b => View b (fun x => if p (j x) then u x else v x)) := by
  have k := h (fun i => if p i then 1 else 0)
  refine (scaled r w k (s.sub t)).map fun b l z => (z.add (t.mono l)).congr ?_
  intro x
  by_cases e : p (j x) <;> simp [e]

end

/-! Which of the whole fields are observed at each pilot? (sec:packing). -/

/-- Pilot classes with the particular prefix stage suppressed. -/
inductive Kind where
  | line
  | full
  | prior
  | skip
  deriving DecidableEq, Fintype

/-- Map each pilot to its class. -/
def kind : Mode → Kind
  | .line => .line
  | .full => .full
  | .prior _ => .prior
  | .skip => .skip

/-- There are four classes. -/
lemma kinds : Fintype.card Kind = 4 := by decide

/-- Test whether a particular address is shared at this pilot. -/
def address (b : Bool) (k : Kind × Bool) : Prop :=
  k.1 = .full ∨ k.1 = .prior ∨ (k.1 = .line ∧ b = k.2)

/-- Determine whether to expose the shared weight vector. -/
def sharedWeight (m : Mode) := kind m = .full ∨ kind m = .prior

/-- Determine whether a challenge coordinate is visible. -/
def shown (i : Step) : Mode → Prop
  | .line | .full => True
  | .prior j => i < j
  | .skip => False

/-- Merge shared fields with private filler according to the pilot and type. -/
def merge (m : Mode) (t : Bool) (s v : Geo F) : Geo F :=
  ((if address false (kind m,t) then s.1.1 else v.1.1,
    if address true (kind m,t) then s.1.2 else v.1.2),
    if sharedWeight m then s.2.1 else v.2.1,
    (fun i => if shown i m then s.2.2.1 i else v.2.2.1 i),
    if m = .full then s.2.2.2 else v.2.2.2)

/-- Apply the private translation only to the line origin. -/
def shifted (m : Mode) (s : Geo F) (x : F) (u : V F) : Geo F :=
  (s.1,s.2.1,if kind m = .line then s.2.2.1 - x • u else s.2.2.1,s.2.2.2)

/-! costfirst.tex. Checking the multiplexed geometry at every pilot. -/
variable (d : Control F) (w : Shared F) (p : Private F)

omit [Field F] in
/-- The coordinatewise selection gives the exact padded challenge prefix (sec:intermediate). -/
lemma mixed (j : Step) (z v : V F) :
    (fun i => if i < j then z i else v i) =
      Slot.extendPast j (Stage.past j z) v := by
  funext i
  unfold Slot.extendPast
  by_cases h : i < j
  · rw [if_pos h,dif_pos (show i.val < j.val from h)]
    rfl
  rw [if_neg h,dif_neg (show ¬i.val < j.val from h)]

/-- The selected geometry agrees with the slot question for every pilot mode (sec:intermediate). -/
lemma covers :
    merge (Slot.play d p.1) (Slot.bit d w.1.1)
      (shifted (Slot.play d p.1) w.2 p.2.2.1 (Slot.raw p)) (Slot.fill p) =
    Slot.cover d w p := by
  unfold Slot.cover
  cases h : Slot.play d p.1 with
  | line =>
    cases Slot.bit d w.1.1 <;>
      simp [merge,shifted,address,kind,sharedWeight,shown,Slot.single,Slot.insert,
        Arc.key,Wide.through,Slot.bearing] <;> rfl
  | full => simp [merge,shifted,address,kind,sharedWeight,shown]
  | skip => simp [merge,address,kind,sharedWeight,shown]
  | prior j =>
    simp [merge,shifted,address,kind,sharedWeight,shown,Slot.masked,mixed]

end MIPStar.GapFormal.ScalePrice.Wiring
