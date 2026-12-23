import Connes.HalfGap.Base
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.MenuCost
import Connes.HalfGap.Game.MenuMass
import Connes.HalfGap.Lemmas.CutoffPenalty

/-! Use the next challenge as multiplier before projecting to fifteen bits. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
open ScalePrice.Lists (push)
variable [CharP F 2] [Fintype F] (q : Fintype.card F = 2^18)
namespace Boundary

abbrev Tag := Fin 32768

/-- Binary vectors of length fifteen (sec:reuse). -/
abbrev Bits := Fin 15 → ZMod 2

/-- A fifteen-bit vector has 32768 possible values (sec:reuse). -/
lemma bits : Fintype.card Bits = 32768 := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  decide

/-- Identify the binary vector alphabet with the transmitted fifteen-bit symbols (sec:reuse). -/
def rename : Bits ≃ Tag :=
  Fintype.equivOfCardEq (by rw [bits,Fintype.card_fin])

include q in
/-- Choose a surjective additive map from the field to fifteen bits (sec:reuse). -/
theorem projection : ∃ f : F →+ Bits, Function.Surjective f := by
  letI := ZMod.algebra (F) 2
  let b := Module.finBasis (ZMod 2) (F)
  have m := Fintype.card_congr b.equivFun.toEquiv
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,q] at m
  let n := Module.finrank (ZMod 2) (F)
  have e : n = 18 := Nat.pow_right_injective (by decide : 2 ≤ 2) m.symm
  let i : Fin 15 ↪ Fin n := Fin.castLEEmb (by omega)
  refine ⟨⟨⟨fun x j => b.equivFun x (i j),?_⟩,?_⟩,?_⟩
  · funext j; simp
  · intro x y; funext j; simp
  · intro x
    let a : Fin n → ZMod 2 := Function.extend i x 0
    exact ⟨b.equivFun.symm a,funext fun j => by
      change b.equivFun (b.equivFun.symm a) (i j) = x j
      rw [LinearEquiv.apply_symm_apply]
      exact i.injective.extend_apply _ _ j⟩

def Good (f : F → Tag) : Prop :=
  ∀ x y : F, x ≠ y → (Draw.uniform F).E (fun z =>
    if f (z*x) = f (z*y) then 1 else 0) ≤ 1/32768

omit [CharP F 2] in
lemma collide (f : F →+ Bits) (h : Function.Surjective f) :
    Good (rename ∘ f) := by
  intro x y ne
  have a := Quartz.collision f ne
  simp only [← sum_filter,sum_const,smul_eq_mul,mul_one] at a
  have b := push f (map_add f) h (fun z => if z = 0 then 1 else 0)
  simp only [Draw.E,Draw.uniform,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at b
  simp only [Function.comp_apply,rename.injective.eq_iff,Draw.E,Draw.uniform,← mul_sum,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_one,a,b,bits]
  norm_num [Finset.filter_eq']

include q in
theorem available : ∃ f : F → Tag, Good f := by
  obtain ⟨f,hf⟩ := projection q
  exact ⟨_,collide f hf⟩
end Boundary
end MIPStar.GapFormal.HalfGap.Wire
end

/-! One shared 15-bit field per internal boundary and a computed endpoint. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]

abbrev Mark (F : Type) := F ⊕ Boundary.Tag

abbrev Hash := Fin 256

abbrev Triple (F : Type) := (Mark F × Mark F) × Hash

abbrev Selector (F : Type) := Fin 5 → F

def pointAt (z : Path F) (t : F) : Point F := Fin.cons t z

namespace Boundary
variable (π : F → Tag) (z : Path F) (j : Fin 17)

/-- Initial and final claims remain unshortened. Only the internal claims lose three bits. -/
def project (u : F) : Mark F :=
  if h : 0 < j.val ∧ j.val < 16 then .inr (π (z ⟨j.val,h.2⟩ * u)) else .inl u

lemma start (u : F) : project π z 0 u = .inl u := dif_neg (by decide)

lemma finish (u : F) : project π z (Fin.last 16) u = .inl u := dif_neg (by decide)

def layer (k : Fin 15) : Fin 17 := k.succ.castSucc

/-- The reader reconstructs the last outgoing claim by applying the integrand. -/
def value (last : Selector F → F) (c : Chain F) : Mark F :=
  if z : j.val = 0 then .inl c.1 else
    if h : j.val < 16 then .inr (c.2.1 ⟨j.val-1,by omega⟩)
    else .inl (last c.2.2.1)

omit [Field F] in
lemma from_start (last : Selector F → F) (c : Chain F) :
    value 0 last c = .inl c.1 := by simp [value]

omit [Field F] in
lemma at_end (last : Selector F → F) (c : Chain F) :
    value (Fin.last 16) last c = .inl (last c.2.2.1) := by simp [value]

def send (s : Fin 17 → F) (v : Selector F) (m : Fin 16 → Hash) : Chain F :=
  (s 0,fun k => π (z k.succ * s (layer k)),v,m)

theorem read (s : Fin 17 → F) (v : Selector F) (m : Fin 16 → Hash)
    (last : Selector F → F) (e : last v = s (Fin.last 16)) :
    value j last (send π z s v m) = project π z j (s j) := by
  by_cases a : j.val = 0
  · have : j = 0 := Fin.ext a
    subst j
    rw [from_start,start]
    rfl
  by_cases b : j.val < 16
  · have h : 0 < j.val ∧ j.val < 16 := ⟨by omega,b⟩
    let k : Fin 15 := ⟨j.val-1,by omega⟩
    have p : k.succ = ⟨j.val,b⟩ := Fin.ext (by simp [k]; omega)
    have t : layer k = j := Fin.ext (by simp [layer,k]; omega)
    rw [project,dif_pos h,value,dif_neg a,dif_pos b]
    change Sum.inr (π (z k.succ * s (layer k))) = _
    rw [p,t]
  have : j = Fin.last 16 := Fin.ext (by simp; omega)
  subst j
  rw [at_end,finish]
  exact congrArg Sum.inl e
end Boundary
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Impose every compatible visible comparison
in both orientations, including hidden selectors. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F]

structure Protocol (X F : Type) [Fintype F] where
  lines : Point F → Draw (Line F)
  batches : Draw (Batch F)
  atSlot : Batch F → Fin 12 → Point F
  scalar : Point F → Word F → F
  compress : Batch F → Fin 12 → F → Seven
  last : Pair X → Path F → Selector F → F
  total : Report F → F
  π : F → Boundary.Tag
  hash : Index → Report F → Hash

namespace Protocol
variable (e : Protocol X F)

def tell (i : Pair X) (r : Packet F) (j : Fin 17) (b : Reply F) :=
  Boundary.value j (e.last i r.1) b.2.2.1

def triple (i : Pair X) (r : Packet F) (j : Fin 16) (b : Reply F) : Triple F :=
  ((e.tell i r j.castSucc b,e.tell i r j.succ b),b.2.2.1.2.2.2 j)

def project (z : Path F) (j : Fin 17) (x : F) := Boundary.project e.π z j x

def image (z : Path F) (j : Fin 16) (p : Report F) :=
  (e.project z j.castSucc (e.total p),e.project z j.succ (evalAt (n:=39) (z j) p))

def fields (r : Packet F) (j : Fin 16) (b : Reply F) : Triple F :=
  (e.image r.1 j b.2.2.2,e.hash r.2 b.2.2.2)

/-- Only the selector is hidden from the full respondent in the final comparison. -/
def point (t : F) (b : Reply F) := evalAt (n:=4) t b.2.2.1.2.2.1

/-- Each compared summary can be observed by all its Boolean coordinates. This also handles a
different number of comparisons at each pair (sec:prices). -/
inductive Edge : Prompt X F → Prompt X F →
    (Reply F → Bool) → (Reply F → Bool) → Prop
  | P (i : X) (z : Point F) (v w : Line F)
      (hv : (e.lines z).w v ≠ 0) (hw : (e.lines z).w w ≠ 0) (k : F → Bool) :
      Edge (line i v) (line i w)
        (fun b => k (e.scalar z b.1)) (fun b => k (e.scalar z b.1))
  | J (i : X) (u : Batch F) (s : Fin 12) (w : Line F)
      (hw : (e.lines (e.atSlot u s)).w w ≠ 0) (k : Seven → Bool) :
      Edge (line i w) (batch i u)
        (fun b => k (e.compress u s (e.scalar (e.atSlot u s) b.1))) (fun b => k (b.2.1 s))
  | A (i : Pair X) (r : Packet F) (t : F) (w : Line F)
      (hw : (e.lines (pointAt r.1 t)).w w ≠ 0) (k : F → Bool) :
      Edge (line (front i) w) (full i r)
        (fun b => k (e.scalar (pointAt r.1 t) b.1)) (fun b => k (point t b))
  | C (i : Pair X) (r : Packet F) (j : Fin 16) (k : Triple F → Bool) :
      Edge (full i r) (short i j (past j r.1))
        (fun b => k (e.triple i r j b)) (fun b => k (e.fields r j b))
  | B (i : Pair X) (r u : Packet F) (k : F → Bool) :
      Edge (full (back i) u) (full i r) (fun b => k b.2.2.1.1) (fun b => k b.2.2.1.1)

/-- All comparisons compatible with this ordered visible pair must pass (sec:prices). -/
def check (x y : Prompt X F) (b d : Reply F) : Prop :=
  ∀ f g, e.Edge x y f g → f b = g d

/-- Check both orders of all compatible comparisons (sec:prices). -/
def verify (x y : Prompt X F) (b d : Reply F) : Bool :=
  decide (e.check x y b d ∧ e.check y x d b)

/-- Acceptance forces equality for each compatible edge (sec:prices). -/
lemma test {U : Type} {x y : Prompt X F} {b d : Reply F}
    {f g : Reply F → U} (h : e.verify x y b d)
    (a : ∀ k : U → Bool, e.Edge x y (fun b => k (f b)) (fun b => k (g b))) :
    f b = g d := by
  have he := (of_decide_eq_true h).1 _ _ (a (fun u => decide (f b = u)))
  simpa only [decide_true,eq_comm (a:=true),decide_eq_true_eq] using he

/-- The visible predicate is symmetric under exchange of players (sec:prices). -/
lemma swap {x y : Prompt X F} {b d : Reply F} (h : e.verify x y b d) :
    e.verify y x d b := decide_eq_true (of_decide_eq_true h).symm

end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Simultaneous comparison and the dependence on the single encoded reply field. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F]
namespace Protocol
variable (e : Protocol X F)

/-- Boolean coordinates for all possible readout pairs (sec:prices). -/
abbrev Blocks (F : Type) := (Reply F → Bool) × (Reply F → Bool) → Bool

/-- Left tuple of active comparison bits with inactive entries set to false (sec:prices). -/
def takeL (x y : Prompt X F) (b : Reply F) : Blocks F :=
  fun z => if e.Edge x y z.1 z.2 then z.1 b else false

/-- Right tuple of active comparison bits with inactive entries set to false (sec:prices). -/
def takeR (x y : Prompt X F) (b : Reply F) : Blocks F :=
  fun z => if e.Edge x y z.1 z.2 then z.2 b else false

section Pure

/-- One tuple equality expresses every ordered comparison at the visible pair (sec:prices). -/
lemma collect (x y : Prompt X F) (b d : Reply F) :
    e.check x y b d ↔ e.takeL x y b = e.takeR x y d := by
  constructor
  · intro h
    funext z
    unfold takeL takeR
    split
    · exact h _ _ ‹_›
    · rfl
  · intro h f g he
    have := congrFun h (f,g)
    simpa only [takeL,takeR,if_pos he] using this

/-- Changing unused reply fields preserves acceptance in the given order (sec:prices). -/
lemma respects {x y : Prompt X F} {b b' d d' : Reply F}
    (h : e.check x y b d) (hb : Same x b' b) (hd : Same y d' d) :
    e.check x y b' d' := by
  intro f g he
  have hh := h f g he
  cases he <;>
    simp only [line,batch,full,short,Same,point,triple,tell,fields] at hb hd hh ⊢ <;>
    rw [hb,hd] <;> exact hh
end Pure
variable [Fintype X] [Nonempty X]
open Menu
variable (m : Menu (Prompt X F))

omit [Nonempty X] in
/-- Combining both orders gives a comparison game (sec:prices). -/
theorem compares : Comparison (m.physical e.verify) := by
  refine ⟨Blocks F × Blocks F,inferInstance,
    fun x y b => (e.takeL x y b,e.takeR y x b),
    fun x y d => (e.takeR x y d,e.takeL y x d),?_⟩
  intro x y b d
  change e.verify x y b d = true ↔ _
  rw [verify,decide_eq_true_eq,e.collect,e.collect,Prod.mk.injEq,eq_comm (a:=e.takeL y x d)]

omit [Fintype X] [Nonempty X] in
theorem stable : Stable e.verify := by
  intro x y u v w t a b h
  have p := of_decide_eq_true h
  exact decide_eq_true ⟨e.respects p.1 a b,e.respects p.2 b a⟩
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Each of the five designated observations is forced by acceptance. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F]

namespace Protocol
variable (e : Protocol X F)

/-- A passing pair of lines has equal values at the selected point (sec:packed). -/
theorem compare_line {i : X} {z : Point F} {w v : Line F}
    (hw : (e.lines z).w w ≠ 0) (hv : (e.lines z).w v ≠ 0)
    {a c} (h : e.verify (line i w) (line i v) a c) :
    e.scalar z a.1 = e.scalar z c.1 :=
  e.test (f:=fun a => e.scalar z a.1) (g:=fun c => e.scalar z c.1) h
    (Edge.P i z w v hw hv)

/-- A passing batch digest matches the compressed line value at the sampled slot (sec:packed). -/
theorem compare_batch {i : X} {u : Batch F} {s : Fin 12} {w : Line F}
    (hw : (e.lines (e.atSlot u s)).w w ≠ 0)
    {a c} (h : e.verify (line i w) (batch i u) a c) :
    e.compress u s (e.scalar (e.atSlot u s) a.1) = c.2.1 s :=
  e.test (f:=fun a => e.compress u s (e.scalar (e.atSlot u s) a.1))
    (g:=fun c => c.2.1 s) h (Edge.J i u s w hw)

theorem compare_full {i : Pair X} {r : Packet F} {w : Line F} {t : F}
    (hw : (e.lines (pointAt r.1 t)).w w ≠ 0)
    {a c} (h : e.verify (line (front i) w) (full i r) a c) :
    e.scalar (pointAt r.1 t) a.1 = point t c :=
  e.test (f:=fun b => e.scalar (pointAt r.1 t) b.1) (g:=point t) h (Edge.A i r t w hw)

theorem compare_prefix {i : Pair X} {r : Packet F} {j : Fin 16}
    {a c} (h : e.verify (full i r) (short i j (past j r.1)) a c) :
    e.triple i r j a = e.fields r j c :=
  e.test (f:=e.triple i r j) (g:=e.fields r j) h (Edge.C i r j)

theorem compare_initial {i : Pair X} {r u : Packet F}
    {a c} (h : e.verify (full (back i) u) (full i r) a c) :
    a.2.2.1.1 = c.2.2.1.1 :=
  e.test (f:=fun b => b.2.2.1.1) (g:=fun b => b.2.2.1.1) h (Edge.B i r u)
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! Predicted boundary strings for all outcomes and detection by the hidden selector. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F]

namespace Protocol
variable (e : Protocol X F)

/-- The predicted transcript for a local outcome. Only honest labels need a short selector. -/
structure Ledger (L : Type) where
  ok : L → Bool
  clean : L → Prop
  reading : L → Point F → F
  word : L → Line F → Word F
  honest : ∀ l z w, (e.lines z).w w ≠ 0 → e.scalar z (word l w) = reading l z
  start : Pair X → L → F
  sums : Pair X → Path F → Fin 17 → L → F
  reports : Pair X → (j : Fin 16) → Past F j → L → Report F
  letters : L → Path F → Selector F
  first : ∀ i z, sums i z 0 = start i
  last : ∀ i z l, sums i z (Fin.last 16) l = e.last i z (letters l z)
  before : ∀ i z j l, sums i z j.castSucc l = e.total (reports i j (past j z) l)
  after : ∀ i z j l, sums i z j.succ l = evalAt (n:=39) (z j) (reports i j (past j z) l)
  evaluate : ∀ l, clean l → ∀ z t, evalAt (n:=4) t (letters l z) = reading l (pointAt z t)
  detect : ∀ l z v, letters l z ≠ v →
    (Draw.uniform F).E (fun t =>
      if reading l (pointAt z t) = evalAt (n:=4) t v then 1 else 0) ≤ 13/262144
variable {e} {L : Type} (b : e.Ledger L)

namespace Ledger

def truth (i : Pair X) (r : Packet F) (j : Fin 17) (l : L) : Mark F :=
  e.project r.1 j (b.sums i r.1 j l)

lemma first_truth (i : Pair X) (r : Packet F) (l : L) :
    b.truth i r 0 l = .inl (b.start i l) := by
  rw [truth,b.first,project,Boundary.start]

lemma last_truth (i : Pair X) (r : Packet F) (l : L) :
    b.truth i r (Fin.last 16) l = .inl (e.last i r.1 (b.letters l r.1)) := by
  rw [truth,b.last,project,Boundary.finish]

lemma adjacent (i : Pair X) (r : Packet F) (j : Fin 16) (l : L) :
    (b.truth i r j.castSucc l,b.truth i r j.succ l) =
      e.image r.1 j (b.reports i j (past j r.1) l) := by
  rw [truth,truth,b.before,b.after]
  rfl

lemma hidden (i : Pair X) (r : Packet F) (l : L) (c : Reply F)
    (h : b.truth i r (Fin.last 16) l ≠ e.tell i r (Fin.last 16) c) :
    (Draw.uniform F).E (fun t =>
      if b.reading l (pointAt r.1 t) = point t c then 1 else 0) ≤ 13/262144 := by
  rw [last_truth,tell,Boundary.at_end] at h
  apply b.detect
  intro k
  exact h (by rw [k])
end Ledger
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end

/-! One synchronous strategy supplies all four prompt types. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Wire
open Finset Signal Connes.Dinur
open ScalePrice.Wire (evalAt)
open scoped Classical
set_option maxHeartbeats 1150000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {X F : Type} [Field F]
variable [Fintype F] {L : Type}

namespace Protocol
variable {e : Protocol X F} (b : e.Ledger L)

namespace Ledger

def chain (i : Pair X) (r : Packet F) (l : L) : Chain F :=
  Boundary.send e.π r.1 (fun j => b.sums i r.1 j l) (b.letters l r.1)
    (fun j => e.hash r.2 (b.reports i j (past j r.1) l))

lemma read (i : Pair X) (r : Packet F) (l : L) (j : Fin 17) :
    Boundary.value j (e.last i r.1) (b.chain i r l) = b.truth i r j l :=
  Boundary.read _ _ _ _ _ _ _ (b.last i r.1 l).symm

lemma start_chain (i : Pair X) (r : Packet F) (l : L) :
    (b.chain i r l).1 = b.start i l := congrFun (b.first i r.1) l

lemma check_chain (i : Pair X) (r : Packet F) (l : L) (j : Fin 16)
    (a c : Reply F) (ha : a.2.2.1 = b.chain i r l)
    (hc : c.2.2.2 = b.reports i j (past j r.1) l) :
    e.triple i r j a = e.fields r j c := by
  rw [triple,fields,tell,tell,ha,hc,b.read,b.read,b.adjacent]
  rfl

def respond : Prompt X F → L → Reply F
  | .inl z, l => (b.word l z.2, Classical.arbitrary _)
  | .inr (.inl z), l =>
    (Classical.arbitrary _,fun s => e.compress z.2 s (b.reading l (e.atSlot z.2 s)),
      Classical.arbitrary _)
  | .inr (.inr (.inl (i,r))), l =>
    (Classical.arbitrary _,Classical.arbitrary _,b.chain i r l,Classical.arbitrary _)
  | .inr (.inr (.inr (i,⟨j,u⟩))), l =>
    (Classical.arbitrary _,Classical.arbitrary _,Classical.arbitrary _,b.reports i j u l)
variable {Z A : Type} [Fintype A] (S : Synchronous Z A) (q : X → Z)
    (l : X → A → L)

def answer (x : Prompt X F) (u : A) := b.respond x (l (site x) u)

def Correct :=
  (∀ i u, b.clean (l i u)) ∧
  ∀ i j u v, S.corr (q i) (q j) u v ≠ 0 →
    ∀ k, b.start (i,j,k) (l i u) = b.start (j,i,k) (l j v)
variable (h : b.Correct S q l)
include h

lemma ordered (x y : Prompt X F) (u v : A)
    (hc : S.corr (q (site x)) (q (site y)) u v ≠ 0) :
    e.check x y (b.answer l x u) (b.answer l y v) := by
  intro f g p
  cases p with
  | P i z a c ha hc' k =>
    have eq := S.agree (q i) u v hc
    subst v
    simp only [answer,respond,site,line,b.honest _ _ _ ha,b.honest _ _ _ hc']
  | J i a j w hw k =>
    have eq := S.agree (q i) u v hc
    subst v
    simp only [answer,respond,site,line,batch,b.honest _ _ _ hw]
  | A i r t a ha k =>
    have eq := S.agree (q (front i)) u v hc
    subst v
    simp only [answer,respond,site,line,full,point,b.honest _ _ _ ha,chain,Boundary.send,
      b.evaluate _ (h.1 _ _)]
  | C i r j k =>
    have eq := S.agree (q (front i)) u v hc
    subst v
    exact congrArg k (b.check_chain i r (l (front i) u) j _ _ rfl rfl)
  | B i r r' k =>
    simp only [answer,respond,site,full,b.start_chain]
    exact congrArg k (h.2 _ _ _ _ hc i.2.2)

theorem perfect : Mirrors e.verify := by
  refine ⟨Z,A,inferInstance,S,fun x => q (site x),fun y => q (site y),
    b.answer l,b.answer l,?_⟩
  intro x y u v hc
  refine decide_eq_true ⟨b.ordered S q l h x y u v hc,b.ordered S q l h y x v u ?_⟩
  rwa [S.symmetric]

end Ledger
end Protocol
end MIPStar.GapFormal.HalfGap.Wire
end
