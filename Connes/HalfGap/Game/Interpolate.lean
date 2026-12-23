import Connes.HalfGap.Base
import Connes.HalfGap.Game.CastSides
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.FormValue
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice

/-! Answer interpolation and selection with twin blocks. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open First.Slot (Control Prompt Private Shared Pad)

section
variable [Fintype F] [CharP F 2] (r : Root F)
open ScalePrice.Wire (evalAt evaluate)
variable {n : ℕ} {t : X → F}

omit [Fintype F] [CharP F 2] in
/-- Express an evaluation by its constant term and the tail polynomial (sec:packing). -/
lemma recur (s : F) (v : Fin (n+2) → F) :
    evalAt s v = v 0 + evalAt s (Fin.tail v) * s := by
  rw [ScalePrice.Wire.evaluate,ScalePrice.Wire.evaluate,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,← mul_assoc,← sum_mul]
  rfl

omit [Fintype F] [CharP F 2] in
/-- Evaluate at a fixed field element using only linear observations (sec:packing). -/
lemma fixed (s : F) {v : X → Fin (n+1) → F} (k : View a v) :
    Seen a (fun x => evalAt s (v x)) := by
  simp only [ScalePrice.Wire.evaluate]
  exact Seen.sum (u:=fun i x => v x i * s^i.val) fun i =>
    ((k.atIndex i).seen.scale _).congr fun x => mul_comm _ _

include r in
omit [Fintype F] [CharP F 2] in
/-- Evaluate at a variable argument using Horner's recurrence (sec:packing). -/
lemma horner (h : Seen a t) {v : X → Fin (n+1) → F} (k : View a v) :
    Can a (n*1) (fun b => Seen b (fun x => evalAt (t x) (v x))) := by
  induction n with
  | zero =>
    refine Can.pure fun _ l => (((k.atIndex 0).seen).mono l).congr fun x => ?_
    rw [ScalePrice.Wire.evaluate,Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one]
  | succ n ih =>
    have u : View a (fun x => Fin.tail (v x)) :=
      View.array fun i => k.atIndex i.succ
    rw [Nat.succ_mul]
    refine (ih u).seq fun b d e => ?_
    refine (e.mul r (h.mono d)).map fun c f g => ?_
    exact ((((k.atIndex 0).seen).mono (d.trans f)).add g).congr fun x => (recur ..).symm
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m n : X → Mode} {z : X → V F} {k : X → Stage.Report F} {y : X → Answer F}

/-- Read the selected prefix stage with a default for other modes (sec:packing). -/
def stage : Mode → Step
  | .prior i => i
  | _ => 0

include r in
omit [Fintype F] [CharP F 2] in
/-- Select one field entry by an available lookup (sec:packing). -/
lemma select [Fintype I] {j : X → I} (h : Lookup a j)
    {v : X → I → F} (k : View a v) :
    Can a (Fintype.card I * 1) (fun b => Seen b (fun x => v x (j x))) := by
  let f (i : I) (x : X) : F := if i = j x then 1 else 0
  have g := Seen.products r (u:=f) (v:=fun i x => v x i)
    (fun i => h (fun u => if i = u then 1 else 0)) (fun i => (k.atIndex i).seen)
  refine g.map fun _ _ t =>
    (Seen.sum (u:=fun i x => f i x * v x i) t).congr fun x => ?_
  simp [f,ite_mul]

omit [Fintype F] [CharP F 2] in
/-- Extract all chain coordinates by a linear map (sec:packing). -/
lemma chain (l : View a y) : View a (fun x => Slot.chain (y x)) :=
  (View.array fun i => l.atIndex (Slot.slot (.inl i))).pair
    (View.array fun j => l.atIndex (Slot.slot (.inr j)))

omit [Fintype F] [CharP F 2] in
/-- Extract the short coefficient report by a linear map (sec:packing). -/
lemma prev (l : View a y) : View a (fun x => Slot.report (y x)) :=
  View.array fun i => l.atIndex (Slot.front i)

include r in
/-- Select the adjacent claims and hash using three arrays of 153 entries (sec:packing). -/
lemma full (l : View a y) (h : Lookup a n) :
    Can a (459*1) (fun b => View b (fun x => Stage.triple (stage (n x)) (Slot.chain (y x)))) := by
  let t := Slot.chain ∘ y
  have u := select r (h.map stage) (v:=fun x i => (t x).1 i.castSucc)
    (View.array fun i => (chain l).fst.atIndex _)
  have v := select r (h.map stage) (v:=fun x i => (t x).1 i.succ)
    (View.array fun i => (chain l).fst.atIndex _)
  have w := select r (h.map stage) (chain l).snd
  exact ((u.pair v).pair w).map fun _ _ k => (k.1.1.view.pair k.1.2.view).pair k.2.view
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m n : X → Mode} {z : X → V F} {k : X → Stage.Report F} {y : X → Answer F}
variable [Algebra (ZMod 2) F]
open ScalePrice.Wire (evalAt)
open Stage (Report checksum supply)

omit [Fintype F] in
/-- Compute the checksum using four fixed evaluations (sec:packing). -/
lemma checksum_seen (h : View a y) :
    Seen a (fun x => checksum r.sym (fun t => evalAt (n:=68) t (Slot.report (y x)))) :=
  Seen.sum (u:=fun i x => evalAt (n:=68) (r.sym i) (Slot.report (y x)))
    (fun i => fixed (r.sym i) (prev h))

omit [Algebra (ZMod 2) F] in
include r in
omit [Fintype F] [CharP F 2] in
/-- Form the independent linear hash of the 69 coefficients (sec:packing). -/
lemma hash (l : View a y) (h : View a k) :
    Can a (69*1) (fun b => Seen b (fun x => Power.linear (k x) (Slot.report (y x)))) := by
  have g := Seen.products r (u:=fun i x => k x i) (v:=fun i x => Slot.report (y x) i)
    (fun i => (h.atIndex i).seen) (fun i => ((prev l).atIndex i).seen)
  exact g.map fun _ _ p => Seen.sum (u:=fun i x => k x i * Slot.report (y x) i) p

/-- Build the prefix triple using at most 290 field products (sec:packing). -/
lemma supply_seen (l : View a y) (h : View a k) (t : Lookup a m) (u : View a z) :
    Can a (290*1) (fun b =>
      View b (fun x => supply r.sym (z x (stage (m x))) (k x) (Slot.report (y x)))) := by
  have g := (select r (t.map stage) u).seq (n:=68*1) fun _ p q =>
    horner r q ((prev l).mono p)
  exact (g.pair (hash r l h)).map fun _ p q =>
    (((checksum_seen r l).mono p).view.pair q.1.view).pair q.2.view
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {A B : Type} [AddCommGroup A] [Module F A] [Fintype A]
    [AddCommGroup B] [Module F B] [Fintype B]
    {j : X → I} {u v : X → A} {f g : X → F} {n : ℕ}

include r in
omit [Fintype F] [CharP F 2] in
/-- Select one of two scalars with one field product (sec:packing). -/
lemma scalar (h : Lookup a j) (p : I → Prop) (s : Seen a f) (t : Seen a g) :
    Can a 1 (fun b => Seen b (fun x => if p (j x) then f x else g x)) := by
  have k := h (fun i => if p i then 1 else 0)
  refine (k.mul r (s.sub t)).map fun b l z => (z.add (t.mono l)).congr ?_
  intro x
  by_cases e : p (j x) <;> simp [e]

include r in
omit [CharP F 2] in
/-- Multiply a vector by a variable scalar in field coordinates (sec:packing). -/
lemma scaled (w : Width F A n) (s : Seen a f) (t : View a u) :
    Can a (n*1) (fun b => View b (fun x => f x • u x)) := by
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
/-- Choose between two vectors with one product per field coordinate (sec:packing). -/
lemma choose (w : Width F A n) (h : Lookup a j) (p : I → Prop) (s : View a u) (t : View a v) :
    Can a (n*1) (fun b => View b (fun x => if p (j x) then u x else v x)) := by
  have k := h (fun i => if p i then 1 else 0)
  refine (scaled r w k (s.sub t)).map fun b l z => (z.add (t.mono l)).congr ?_
  intro x
  by_cases e : p (j x) <;> simp [e]
end
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Compute a masked question from the flags and the directions. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Cable
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open First.Slot (Control Prompt Private Shared Pad)

section

/-- Pilot classes with the particular prefix stage suppressed (sec:packing). -/
inductive Kind where
  | line
  | full
  | prior
  | skip
  deriving DecidableEq, Fintype

/-- Map each pilot to its class (sec:packing). -/
def kind : Mode → Kind
  | .line => .line
  | .full => .full
  | .prior _ => .prior
  | .skip => .skip

/-- There are four classes (sec:packing). -/
lemma kinds : Fintype.card Kind = 4 := by decide

/-- Test whether a particular address is shared at this pilot (sec:packing). -/
def address (b : Bool) (k : Kind × Bool) : Prop :=
  k.1 = .full ∨ k.1 = .prior ∨ (k.1 = .line ∧ b = k.2)

/-- Determine whether to expose the shared weight vector (sec:packing). -/
def sharedWeight (m : Mode) := kind m = .full ∨ kind m = .prior

/-- Determine whether a challenge coordinate is visible (sec:packing). -/
def shown (i : Step) : Mode → Prop
  | .line | .full => True
  | .prior j => i < j
  | .skip => False

/-- Merge shared fields with private filler according to the pilot and type (sec:packing). -/
def merge (m : Mode) (t : Bool) (s v : Geo F) : Geo F :=
  ((if address false (kind m,t) then s.1.1 else v.1.1,
    if address true (kind m,t) then s.1.2 else v.1.2),
    if sharedWeight m then s.2.1 else v.2.1,
    (fun i => if shown i m then s.2.2.1 i else v.2.2.1 i),
    if m = .full then s.2.2.2 else v.2.2.2)

/-- Apply the private translation only to the line origin (sec:packing). -/
def shifted (m : Mode) (s : Geo F) (x : F) (u : V F) : Geo F :=
  (s.1,s.2.1,if kind m = .line then s.2.2.1 - x • u else s.2.2.1,s.2.2.2)
end

section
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
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {s v : X → Geo F} {u : X → V F} {y : X → F}

include r in
/-- Select the challenge coordinates using 153 field products (sec:packing). -/
lemma choose_z (l : Lookup a m) (h : View a s) (k : View a v) :
    Can a (153*1) (fun b => View b (fun x i =>
      if shown i (m x) then (s x).2.2.1 i else (v x).2.2.1 i)) := by
  let R (i : Step) b := Seen b (fun x =>
    if shown i (m x) then (s x).2.2.1 i else (v x).2.2.1 i)
  have g := Can.each (R:=R) fun i => scalar r l (shown i)
    (h.snd.snd.fst.atIndex i).seen (k.snd.snd.fst.atIndex i).seen
  exact g.map fun _ _ f => View.fields f

include r in
/-- Assemble the geometry fields with 721 products (sec:packing). -/
lemma merge_seen (l : Lookup a m) (q : Lookup a (fun x => (kind (m x),t x)))
    (h : View a s) (k : View a v) :
    Can a (721*1) (fun b => View b (fun x => merge (m x) (t x) (s x) (v x))) := by
  have u := choose r Width.addr q (address false) h.fst.fst k.fst.fst
  have f := choose r Width.addr q (address true) h.fst.snd k.fst.snd
  have w := choose r Width.weight l sharedWeight h.snd.fst k.snd.fst
  have z := choose_z r l h k
  have y := choose r (Width.arr 69) l (· = .full) h.snd.snd.snd k.snd.snd.snd
  refine ((u.pair f).pair (w.pair (z.pair y))).map fun b _ g => ?_
  have last : View b (fun x => if m x = .full then (s x).2.2.2 else (v x).2.2.2) := by
    refine g.2.2.2.congr fun x => ?_
    by_cases e : m x = .full <;> simp [e]
  exact (g.1.1.pair g.1.2).pair (g.2.1.pair (g.2.2.1.pair last))
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {s v : X → Geo F} {u : X → V F} {y : X → F}

include r in
/-- Compute and conditionally apply the private line translation (sec:packing). -/
lemma shift_seen (l : Lookup a m) (h : View a s) (f : Seen a y) (k : View a u) :
    Can a (306*1) (fun b => View b (fun x => shifted (m x) (s x) (y x) (u x))) := by
  refine (scaled r (Width.arr 153) f k).seq (n:=153*1) ?_
  intro b hb g
  have v := h.mono hb
  have z := v.snd.snd.fst
  have d := choose r (Width.arr 153) (l.mono hb) (fun i => kind i = .line) (z.sub g) z
  refine d.map fun c hc p => ((v.fst.mono hc).pair
    ((v.snd.fst.mono hc).pair (p.pair (v.snd.snd.snd.mono hc)))).congr ?_
  intro x
  by_cases e : kind (m x) = .line <;> simp [shifted,e]
variable {w : X → Shared F} {p : X → Private F} (d : Control F)

include r in
/-- Compute the displayed geometry from shared and private fields (sec:packing). -/
lemma cover_seen (l : Lookup a (fun x => Slot.play d (p x).1))
    (q : Lookup a (fun x => (kind (Slot.play d (p x).1),Slot.bit d (w x).1.1)))
    (h : View a w) (k : View a p) :
    Can a (1027*1) (fun b => View b (fun x => Slot.cover d (w x) (p x))) := by
  have z := shift_seen r l h.snd k.snd.snd.fst.seen k.snd.fst.fst
  refine z.seq (n:=721*1) ?_
  intro b hb g
  have v := merge_seen r (l.mono hb) (q.mono hb) g (k.snd.snd.snd.fst.mono hb)
  exact v.map fun _ _ f => f.congr (fun x => covers d (w x) (p x))
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {w : X → Shared F} {p : X → Private F} (d : Control F)

include r in
/-- Choose one of the three candidate flag entries using two products (sec:packing). -/
lemma flag_seen (l : Lookup a (fun x => Slot.play d (p x).1))
    (h : View a w) (k : View a p) :
    Can a 2 (fun b => Seen b (fun x => Slot.flag d (w x) (p x))) := by
  have u := scalar r l (· = .skip) k.snd.fst.snd.seen h.fst.snd.seen
  refine u.seq (n:=1) fun b hb s =>
    (scalar r (l.mono hb) (· = .line) (h.fst.fst.seen.mono hb) s).map ?_
  intro c _ f
  refine f.congr fun x => ?_
  unfold Slot.flag
  cases Slot.play d (p x).1 <;> simp

include r in
/-- Compute the full local question using 1029 field products (sec:packing). -/
lemma visit (l : Lookup a (fun x => Slot.play d (p x).1))
    (q : Lookup a (fun x => (kind (Slot.play d (p x).1),Slot.bit d (w x).1.1)))
    (h : View a w) (k : View a p) :
    Can a (1029*1) (fun b => View b (fun x => Slot.showTo d (w x) (p x))) := by
  refine ((flag_seen r d l h k).pair (cover_seen r d l q h k)).map fun b t f => ?_
  have z := k.mono t
  exact z.fst.pair ((z.snd.fst.fst.pair f.1.view).pair (f.2.pair z.snd.snd.snd.snd))

end
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Dual evaluations, masks and private line translations on the last reference. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

section
variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}

/-- Access to every fixed evaluation of a varying functional (sec:packing). -/
def Knows (a : Bank F X) (l : X → Dual F A) :=
  ∀ v, Seen a (fun x => l x v)

namespace Knows

/-- Enlarging a bank preserves evaluation on fixed vectors (sec:packing). -/
lemma mono (h : Knows a l) (p : a ≤ b) : Knows b l := fun v => (h v).mono p

/-- Pointwise equality transfers all known evaluations (sec:packing). -/
lemma congr (h : Knows a l) (p : ∀ x v, l x v = k x v) : Knows a k :=
  fun v => (h v).congr (fun x => p x v)

/-- Precomposition with a fixed linear map preserves known evaluations (sec:packing). -/
lemma comp (h : Knows a l) (t : B →ₗ[F] A) : Knows a (fun x => (l x).comp t) :=
  fun v => h (t v)

/-- Add the evaluations of two functionals (sec:packing). -/
lemma add (h : Knows a l) (g : Knows a k) : Knows a (fun x => l x + k x) :=
  fun v => (h v).add (g v)
variable {d : X → Dual F (A × B)}

/-- Read the restriction to the left summand (sec:packing). -/
lemma fst (h : Knows a d) : Knows a (fun x => (d x).comp (LinearMap.inl F A B)) :=
  h.comp _

/-- Read the restriction to the right summand (sec:packing). -/
lemma snd (h : Knows a d) : Knows a (fun x => (d x).comp (LinearMap.inr F A B)) :=
  h.comp _

/-- Combine the two restrictions to evaluate on every pair (sec:packing). -/
lemma pair (h : Knows a (fun x => (d x).comp (LinearMap.inl F A B)))
    (g : Knows a (fun x => (d x).comp (LinearMap.inr F A B))) : Knows a d := by
  rintro ⟨u,v⟩
  refine ((h u).add (g v)).congr fun x => ?_
  simp only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,← map_add,
    Prod.mk_add_mk,add_zero,zero_add]
end Knows
end

section
variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}
variable [Fintype F] [CharP F 2] (r : Root F)

omit [CharP F 2] [Fintype F] in
/-- Expand a functional in the coordinates of a linear equivalence (sec:packing). -/
lemma expansion [Fintype I] [DecidableEq I] (d : A ≃ₗ[F] (I → F)) (z : A) (f : Dual F A) :
    f z = ∑ i, d z i * f (d.symm (Pi.single i 1)) := by
  conv_lhs => rw [← d.symm_apply_apply z,pi_eq_sum_univ' (d z)]
  simp only [map_sum,map_smul,smul_eq_mul]

omit [CharP F 2] [Fintype F] in
/-- Values on the coordinate basis determine all fixed evaluations (sec:packing). -/
lemma basis [Fintype I] [DecidableEq I] (d : A ≃ₗ[F] (I → F))
    (h : ∀ i, Seen a (fun x => l x (d.symm (Pi.single i 1)))) : Knows a l := by
  intro z
  exact (Seen.sum (u:=fun i x => d z i * l x (d.symm (Pi.single i 1)))
    (fun i => (h i).scale _)).congr fun _ => (expansion ..).symm

include r in
omit [CharP F 2] in
/-- Compute the functional switched by a selector using one product per coordinate (sec:packing). -/
lemma switch [Fintype A] {n : ℕ} (w : Width F A n)
    (h : Knows a l) {j : X → I} (v : Lookup a j) (p : I → Prop) :
    Can a (n*1) (fun b => Knows b (fun x => if p (j x) then l x else 0)) := by
  let d := coords w
  let e (i : Fin n) := d.symm (Pi.single i 1)
  let f i x := if p (j x) then l x (e i) else 0
  have g := Can.each (R:=fun i b => Seen b (f i))
    fun i => Cable.scalar r v p (h (e i)) (Seen.const 0)
  rw [Fintype.card_fin] at g
  refine g.map fun b _ t => basis d fun i => (t i).congr fun x => ?_
  by_cases k : p (j x) <;> simp [k,f,e]
end

section
variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}
variable [Fintype F] [CharP F 2] (r : Root F)

/-- The bank evaluates the functional after a variable linear map (sec:packing). -/
def Applied (a : Bank F X) (l : X → Dual F A) (p : X → A →ₗ[F] A) :=
  Knows a (fun x => (l x).comp (p x))

namespace Applied

omit [CharP F 2] [Fintype F] in
/-- Combine the actions on the two blocks of a product (sec:packing). -/
lemma prod {f : X → Dual F (A × B)} {p : X → A →ₗ[F] A} {q : X → B →ₗ[F] B}
    (h : Applied a (fun x => (f x).comp (LinearMap.inl F A B)) p)
    (k : Applied a (fun x => (f x).comp (LinearMap.inr F A B)) q) :
    Applied a f (fun x => (p x).prodMap (q x)) := by
  rintro ⟨z,w⟩
  refine ((h z).add (k w)).congr fun x => ?_
  simp only [LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.inl_apply,
    LinearMap.inr_apply,← map_add,Prod.mk_add_mk,add_zero,zero_add]
end Applied

/-- Keep or zero a whole block according to the control (sec:packing). -/
def enable (F A : Type) [Field F] [AddCommGroup A] [Module F A] (p : Prop) : A →ₗ[F] A :=
  if p then LinearMap.id else 0

include r in
/-- Apply a controlled identity using one product per coordinate (sec:packing). -/
lemma enabled [Fintype A] {n : ℕ} (w : Width F A n) (h : Knows a l)
    {j : X → I} (v : Lookup a j) (p : I → Prop) :
    Can a (n*1) (fun b => Applied b l (fun x => enable F A (p (j x)))) := by
  refine (switch r w h v p).map fun _ _ t => Knows.congr t ?_
  intro x z
  by_cases u : p (j x) <;> simp [enable,u]
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

/-- Linear mask on the coordinates shown in each mode (sec:packing). -/
def visible (m : Mode) : V F →ₗ[F] V F :=
  match m with
  | .line | .full => LinearMap.id
  | .prior j => before j
  | .skip => 0

omit [Fintype F] [CharP F 2] in
/-- Keep a coordinate in a visible position and set it to zero in a hidden position
(sec:packing). -/
lemma single (m : Mode) (i : Step) (x : F) :
    visible m (Pi.single i x) =
    if Cable.shown i m then Pi.single i x else 0 := by
  cases m with
  | prior j =>
    funext k
    by_cases h : k = i
    · subst k
      by_cases e : i < j <;> simp [visible,before,Cable.shown,e]
    by_cases e : i < j <;> simp [visible,before,Cable.shown,Pi.single_eq_of_ne h,e]
  | _ => simp [visible,Cable.shown]

include r in
omit [Fintype F] [CharP F 2] in
/-- Restrict a character to the visible point coordinates (sec:packing). -/
lemma restrict {l : X → Dual F (V F)} (h : Knows a l) (v : Lookup a m) :
    Can a (153*1) (fun b => Applied b l (fun x => visible (m x))) := by
  let f (i : Step) (x : X) :=
    if Cable.shown i (m x) then l x (Pi.single i 1) else 0
  have u := Can.each (R:=fun i b => Seen b (f i))
    fun i => Cable.scalar r v (Cable.shown i) (h (Pi.single i 1)) (Seen.const 0)
  refine u.map fun b _ q => basis (LinearEquiv.refl F (V F)) fun i =>
    (q i).congr fun x => ?_
  simp only [f,LinearMap.comp_apply,LinearEquiv.refl_symm,LinearEquiv.refl_apply,single]
  split <;> simp
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

/-- Address blocks enabled by the mode and tag (sec:packing). -/
def addresses (m : Mode) (t : Bool) : First.Pair F →ₗ[F] First.Pair F :=
  (enable F (First.Addr F) (Cable.address false (kind m,t))).prodMap
    (enable F (First.Addr F) (Cable.address true (kind m,t)))

/-- Block diagonal form of the geometry mask (sec:packing). -/
def diagonal (m : Mode) (t : Bool) : Geo F →ₗ[F] Geo F :=
  (addresses m t).prodMap ((enable F (First.Weight F) (Cable.sharedWeight m)).prodMap
    ((visible m).prodMap (enable F (Stage.Report F) (m = .full))))

omit [CharP F 2] [Fintype F] in
/-- The diagonal construction agrees with the geometry mask (sec:packing). -/
lemma diag_eq (m : Mode) (t : Bool) : diagonal (F:=F) m t = mask m t := by
  cases m <;> cases t <;>
    simp [diagonal,addresses,enable,Cable.sharedWeight,Cable.address,kind,visible,mask,pick]

include r in
/-- Apply the mask using one product per geometry coordinate (sec:packing). -/
lemma masked {l : X → Dual F (Geo F)} (h : Knows a l)
    (y : Lookup a m) (f : Lookup a (fun x => (kind (m x),t x))) :
    Can a (721*1) (fun b => Applied b l (fun x => mask (m x) (t x))) := by
  have h₁ := enabled r Width.addr h.fst.fst f (Cable.address false)
  have h₂ := enabled r Width.addr h.fst.snd f (Cable.address true)
  have h₃ := enabled r Width.weight h.snd.fst y Cable.sharedWeight
  have h₄ := restrict r h.snd.snd.fst y
  have h₅ := enabled r (Width.arr 69) h.snd.snd.snd y (· = .full)
  refine ((h₁.pair h₂).pair (h₃.pair (h₄.pair h₅))).map ?_
  rintro b _ ⟨⟨v,w⟩,s,j,k⟩
  simp only [← diag_eq]
  exact Applied.prod (Applied.prod v w) (Applied.prod s (Applied.prod j k))
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

/-- Include a line shift in the geometry space (sec:packing). -/
def line : V F →ₗ[F] Geo F := onLine .line

omit [CharP F 2] [Fintype F] in
/-- The private shift is zero outside line mode (sec:packing). -/
lemma on_line (m : Mode) (u : V F) :
    onLine m u = if m = .line then line u else 0 := by
  cases m <;> simp [line,onLine]

include r in
omit [Fintype F] [CharP F 2] in
/-- Evaluate the variable dot product using 153 products (sec:packing). -/
lemma dot {l : X → Dual F (V F)} (h : Knows a l) (g : View a u) :
    Can a (153*1) (fun b => Seen b (fun x => l x (u x))) := by
  have k := Seen.products r (u:=fun i x => u x i) (v:=fun i x => l x (Pi.single i 1))
    (fun i => (g.atIndex i).seen) (fun i => h _)
  refine k.map fun _ _ j =>
    (Seen.sum (u:=fun i x => u x i * l x (Pi.single i 1)) j).congr fun x => ?_
  exact (expansion (LinearEquiv.refl F (V F)) (u x) (l x)).symm

include r in
/-- Gate the private shift evaluation with one extra product (sec:packing). -/
lemma shift {l : X → Dual F (Geo F)} (h : Knows a l) (k : Lookup a m) (g : View a u) :
    Can a (154*1) (fun b => Seen b (fun x => l x (onLine (m x) (u x)))) := by
  refine (dot r (h.comp line) g).seq (n:=1) fun b hb d => ?_
  refine (Cable.scalar r (k.mono hb) (· = .line) d (Seen.const 0)).map ?_
  intro _ _ f
  exact f.congr fun x => by by_cases t : m x = .line <;> simp [t,on_line]

end
end MIPStar.GapFormal.HalfGap.Desk
end
