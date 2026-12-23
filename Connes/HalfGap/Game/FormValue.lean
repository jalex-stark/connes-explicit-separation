import Connes.HalfGap.Base
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.LinearMatching

/-! Evaluate both levels of a grouped quadratic using just seventeen new pairs. -/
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
open Power (Tail mon tail)

/-- Collect terms with a common outer coordinate (sec:packing). -/
def inside (d : Tail Axis F) (x : Axis → F) (i : Axis) :=
  d.1 i + ∑ j : Sym2 Axis, if left j = i then d.2 j * x (right j) else 0

/-- Rewrite the quadratic tail as seventeen outer products (sec:packing). -/
lemma regroup (d : Tail Axis F) (x : Axis → F) :
    Power.tail d x = ∑ i, inside d x i * x i := by
  simp only [Power.tail,Power.linear,inside,add_mul,sum_add_distrib,Finset.sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mon_eq,← mul_assoc]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
variable [Fintype F] [CharP F 2] (r : Root F)
variable {d : X → Tail Axis F} {z : X → Axis → F}

omit [Fintype F] [CharP F 2] in
/-- Compute an inner linear sum from the available monomial factors (sec:packing). -/
lemma inside_seen (l : ∀ i, Seen a (fun x => (d x).1 i))
    (k : ∀ j, Seen a (fun x => (d x).2 j * z x (right j))) (i : Axis) :
    Seen a (fun x => inside (d x) (z x) i) := by
  refine (l i).add (Seen.sum (u:=fun j x =>
    if left j = i then (d x).2 j * z x (right j) else 0) ?_)
  intro j
  by_cases h : left j = i
  · simpa only [if_pos h] using k j
  simp only [if_neg h]
  exact Seen.const _

include r in
omit [Fintype F] [CharP F 2] in
lemma eval_tail (l : ∀ i, Seen a (fun x => (d x).1 i))
    (k : ∀ j, Seen a (fun x => (d x).2 j * z x (right j)))
    (v : ∀ i, Seen a (fun x => z x i)) :
    Can a (17*1) (fun b => Seen b (fun x => Power.tail (d x) (z x))) := by
  have q := Seen.products r (u:=fun i x => inside (d x) (z x) i) (v:=fun i x => z x i)
    (inside_seen l k) v
  rw [Wiring.axes] at q
  refine q.map fun c _ j => ?_
  simp only [regroup]
  exact Seen.sum (u:=fun i x => inside (d x) (z x) i * z x i) j
variable [Algebra (ZMod 2) F] (e : Frame F) {z : X → V F} {p : X → First.Addr F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

omit [Fintype F] in
lemma lifted (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p)
    (m : towers r e p z ≤ a) (t : Fin 18) :
    Can a (17*1) (fun b => Seen b (fun x => First.value r e (p x) (z x) t)) := by
  have h := eval_tail r (d:=fun x => (liftAddr (p x) t).2) (z:=fun x => liftCoord r e (z x) t)
    (fun i => (Input.unpacked (Input.vec_at (Input.bits e) k.snd.fst i)).raised (frob F t))
    (inner r e m t) (coord r e v t)
  exact h.map fun _ l w => (((Input.unpacked k.fst).raised (frob F t)).mono l).add w

lemma letters (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p)
    (m : towers r e p z ≤ a) :
    Can a 306 (fun b => ∀ i, Seen b (fun x => pointBit r e (p x) (z x) i)) := by
  have u := Can.each (R:=fun t b => Seen b (fun x => First.value r e (p x) (z x) t))
    (lifted r e v k m)
  rw [Fintype.card_fin] at u
  refine u.map fun b _ h i =>
    Seen.sum (u:=fun t x => frob F t (e.traceDual (seven i))*First.value r e (p x) (z x) t)
      (fun t => (h t).scale _)
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Regroup fourteen indicators into a five-bit and a nine-bit word. -/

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
variable {m n : ℕ}

def halves (A : Type) (m n : ℕ) : (Fin (m+n) → A) ≃ (Fin m → A) × (Fin n → A) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

lemma factor (u : Bits (m+n)) (z : Fin (m+n) → F) :
    First.pattern u z = First.pattern (halves _ m n u).1 (halves _ m n z).1 *
      First.pattern (halves _ m n u).2 (halves _ m n z).2 := by
  unfold First.pattern
  rw [← Equiv.prod_comp (finSumFinEquiv (m:=m) (n:=n)),Fintype.prod_sum_type]
  rfl

lemma visible {u : X → Fin m → F} {v : X → Fin n → F}
    (l : ∀ i, Seen a (fun x => u x i)) (k : ∀ j, Seen a (fun x => v x j)) :
    ∀ i, Seen a (fun x => (halves _ m n).symm (u x,v x) i) := by
  intro i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => simpa [halves] using l i
  | inr i => simpa [halves] using k i

def permute : (Fin 128 × Fin 128) ≃ Bits 5 × Bits 9 :=
  ((Equiv.prodCongr (Hash.rename.symm.trans (halves _ 5 2)) Hash.rename.symm).trans
    (Equiv.prodAssoc _ _ _)).trans (Equiv.prodCongr (Equiv.refl _) (halves _ 2 7).symm)

def short (z : Fin 7 → F) := (halves _ 5 2 z).1

def long (z w : Fin 7 → F) := (halves _ 2 7).symm ((halves _ 5 2 z).2,w)

lemma exchange (u v : Fin 128) (z w : Fin 7 → F) :
    First.pattern (Hash.rename.symm u) z * First.pattern (Hash.rename.symm v) w =
    First.pattern (permute (u,v)).1 (short z) * First.pattern (permute (u,v)).2 (long z w) := by
  rw [factor (m:=5) (n:=2) _ z, factor (m:=2) (n:=7) _ (long z w), mul_assoc]
  simp [short,long,permute]
end MIPStar.GapFormal.HalfGap.Cable
end

/-! Table lookups with an asymmetric split. -/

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

lemma reorganize (c : Fin 128 → Fin 128 → F) (z w : Fin 7 → F) :
    (∑ u, First.pattern (Hash.rename.symm u) z *
      ∑ v, First.pattern (Hash.rename.symm v) w * c u v) =
    ∑ i, First.pattern i (short z) *
      ∑ j, First.pattern j (long z w) * Function.uncurry c (permute.symm (i,j)) := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [← Fintype.sum_prod_type' (f:=fun u v => First.pattern (Hash.rename.symm u) z *
    First.pattern (Hash.rename.symm v) w * c u v),
    ← Fintype.sum_prod_type' (f:=fun i j => First.pattern i (short z) *
      First.pattern j (long z w) * Function.uncurry c (permute.symm (i,j)))]
  apply Fintype.sum_equiv permute
  intro x
  simp only [Function.uncurry,Prod.mk.eta,Equiv.symm_apply_apply,exchange]
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
omit [Fintype F] [CharP F 2] in
/-- Evaluate a bilinear form in the two indicator lists using 32 pairs. -/
lemma evaluate (c : Fin 128 → Fin 128 → F) {z w : X → Fin 7 → F}
    (l : Patterns a (fun x => short (z x))) (k : Patterns a (fun x => long (z x) (w x))) :
    Can a 32 (fun b => Seen b (fun x => ∑ u, First.pattern (Hash.rename.symm u) (z x) *
      ∑ v, First.pattern (Hash.rename.symm v) (w x) * c u v)) := by
  let t (i : Bits 5) (x : X) := ∑ j, First.pattern j (long (z x) (w x)) *
    Function.uncurry c (permute.symm (i,j))
  have h (i) : Seen a (t i) := by
    refine Seen.sum (u:=fun j x => First.pattern j (long (z x) (w x)) *
      Function.uncurry c (permute.symm (i,j)))
      (fun v => ((k v).scale _).congr fun x => mul_comm _ _)
  have s := Seen.products r (u:=fun i x => First.pattern i (short (z x))) (v:=t) l h
  rw [show Fintype.card (Bits 5) = 32 by simp [Bits,ZMod.card]] at s
  exact s.map fun _ _ q =>
    (Seen.sum (u:=fun i x => First.pattern i (short (z x)) * t i x) q).congr
      fun x => (reorganize c (z x) (w x)).symm
end MIPStar.GapFormal.HalfGap.Cable
end

/-! All comparison entries from 612 outer products, 540 indicators and 512 products. -/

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
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)
variable {y : X → F} {w : X → First.Weight F}

/-- Require all comparison tables for both roles, bits and candidate answers (sec:packing). -/
def Tables (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (z : X → V F) :=
  ∀ d i j, Seen a (fun x => tab r e c d i (p x) (z x) j)

def Ready (a : Bank F X) (r : Root F) (e : Frame F) (p : X → Pair F) (z : X → V F) :=
  towers r e (fun x => (p x).1) z ≤ a ∧ towers r e (fun x => (p x).2) z ≤ a

def pair := (word e).prod (word e)

lemma compare (v : ∀ i, Stored a (fun x => z x i)) (k : (pair e).Has a p)
    (m : Ready a r e p z) : Can a 1664 (fun b => Tables b r e c p z) := by
  let u x := pointBit r e (p x).1 (z x)
  let w x := pointBit r e (p x).2 (z x)
  refine ((letters r e v k.fst m.1).pair (letters r e v k.snd m.2)).seq (n:=1052) ?_
  intro b _ h
  have l : ∀ i, Seen b (fun x => short (u x) i) := fun i => h.1 (finSumFinEquiv
    (m:=5) (n:=2) (.inl i))
  have t : ∀ i, Seen b (fun x => long (u x) (w x) i) :=
    visible (u:=fun x => (halves _ 5 2 (u x)).2) (v:=w)
      (fun i => h.1 (finSumFinEquiv (m:=5) (n:=2) (.inr i))) h.2
  have L := patterns r (n:=4) (p:=1) (z:=fun x => short (u x)) rfl l
  have M := patterns r (n:=8) (p:=1) (z:=fun x => long (u x) (w x)) rfl t
  refine (L.pair M).seq (n:=512) ?_
  intro g _ a
  let R (j : Bool × Fin 2 × Fin 4) b :=
    Seen b (fun x => tab r e c j.1 j.2.1 (p x) (z x) j.2.2)
  have f := Can.each (R:=R) (fun j => evaluate r
    (fun i v => ↑₂ (c.bit j.1 j.2.1 i v j.2.2)) (z:=u) (w:=w) a.1 a.2)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at f
  exact f.map fun _ _ t d i j => t (d,i,j)

end MIPStar.GapFormal.HalfGap.Cable
end

/-! The full twin-pair count for the cubic selectors and weighted payloads. -/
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

section
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
omit [Fintype F] [CharP F 2] in
/-- Multiply all entries of a nonempty array using one fewer product than entries (sec:packing). -/
lemma product {n : ℕ} {z : Fin (n+1) → X → F} (k : ∀ i, Seen a (z i)) :
    Can a (n*1) (fun b => Seen b (fun x => ∏ i, z i x)) := by
  induction n with
  | zero =>
    refine Can.pure fun b t => ((k 0).mono t).congr fun x => ?_
    exact (Fin.prod_univ_one (fun i => z i x)).symm
  | succ n ih =>
    rw [Nat.succ_mul]
    refine (ih (z:=fun i => z i.succ) (fun i => k i.succ)).seq ?_
    intro b l h
    refine (((k 0).mono l).mul r h).map ?_
    intro _ _ u
    exact u.congr fun x => (Fin.prod_univ_succ (fun i => z i x)).symm

include r in
/-- Compute the full grid selector with 153 stored sums and 152 products (sec:packing). -/
lemma grid {z u : X → V F} (h : View a u) (k : View a z) :
    Can a (153 + 152*1) (fun b => Seen b (fun x => First.mark (u x) (z x))) := by
  let t (i : Step) (x : X) := u x i + z x i
  have v := Can.each (R:=fun i b => Seen b (fun x => t i x ^ 3))
    (fun i => (((h.add k).atIndex i).seen.cube))
  rw [Fintype.card_fin,mul_one] at v
  exact v.seq fun _ _ l => product r (n:=152) (z:=fun i x => 1+(t i x)^3)
    (fun i => (Seen.const _).add (l i))
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {y : X → F}
variable [Algebra (ZMod 2) F]

/-- Make all answer selectors and the legality polynomial available (sec:packing). -/
def Values (a : Bank F X) (r : Root F) (y : X → F) :=
  (∀ j, Seen a (fun x => 1+(y x+r.sym j)^3)) ∧ Seen a (fun x => phi (y x))

include r in
omit [Algebra (ZMod 2) F] in
omit [Fintype F] [CharP F 2] in
/-- Compute the fourth power test using two field products (sec:packing). -/
lemma fourth (h : Seen a y) : Can a 2 (fun b => Seen b (fun x => phi (y x))) := by
  refine (h.mul r h).seq (n:=1) fun b l s => ?_
  refine (s.mul r s).map fun c k t => (t.add ((h.mono l).mono k)).congr fun x => ?_
  unfold phi
  ring

/-- Compute the four answer indicators and legality test with twelve cells (sec:packing). -/
lemma values (h : Seen a y) : Can a 6 (fun b => Values b r y) := by
  let z (j : Fin 4) x := y x+r.sym j
  have u := Can.each (R:=fun j b => Seen b (fun x => z j x ^ 3))
    (fun j => (h.add (Seen.const (r.sym j))).cube)
  exact (u.pair (fourth r h)).map fun _ _ k =>
    ⟨fun j => (Seen.const _).add (k.1 j),k.2⟩
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
variable {y : X → F} {w : X → First.Weight F}

/-- Reuse comparison tables in any larger bank (sec:intermediate). -/
lemma Tables.mono (h : Tables a r e c p z) (l : a ≤ b) : Tables b r e c p z :=
  fun d i j => (h d i j).mono l

/-- Require access to all comparison and legality terms for the two roles (sec:intermediate). -/
def Terms (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (z : X → V F) (y : X → F) :=
  ∀ d i, Seen a (fun x => First.terms r e c d (p x) (z x) (y x) i)

/-- Interpolate one answer summary using four field products (sec:intermediate). -/
lemma component (h : Tables a r e c p z) (k : Values a r y) (d : Bool) (i : Fin 2) :
    Can a (4*1) (fun b =>
      Seen b (fun x => First.summary r e c d i (p x) (z x) (y x))) := by
  let t j x := tab r e c d i (p x) (z x) j
  let l (j : Fin 4) x := 1+(y x+r.sym j)^3
  exact (Seen.products r (u:=t) (v:=l) (h d i) k.1).map
    fun _ _ v => Seen.sum (u:=fun j x => t j x * l j x) v

/-- Compute all terms for both roles with sixteen field products (sec:intermediate). -/
lemma terms (h : Tables a r e c p z) (k : Values a r y) :
    Can a (16*1) (fun b => Terms b r e c p z y) := by
  let R (j : Bool × Fin 2) b :=
    Seen b (fun x => First.summary r e c j.1 j.2 (p x) (z x) (y x))
  have u := Can.each (R:=R) (fun j => component r e c h k j.1 j.2)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at u
  refine u.map fun b hb w d i => ?_
  rcases i with i|i
  · exact w (d,i)
  by_cases t : i = d
  · simp only [First.terms,t,if_true]
    exact k.2.mono hb
  simp only [First.terms,if_neg t]
  exact Seen.const _
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
variable {y : X → F} {w : X → First.Weight F}

/-- Require both weighted payload values to be available (sec:packing). -/
def Outputs (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (w : X → First.Weight F) (z : X → V F) (y : X → F) :=
  ∀ d, Seen a (fun x => First.payload r e c d (p x) (w x) (z x) (y x))

/-- Compute one payload from four weighted terms and the selector (sec:packing). -/
lemma one_output (h : Terms a r e c p z y) (k : View a w)
    (m : Seen a (fun x => First.mark (w x).1 (z x))) (d : Bool) :
    Can a (5*1) (fun b =>
      Seen b (fun x => First.payload r e c d (p x) (w x) (z x) (y x))) := by
  let f i x := (w x).2 i
  let g i x := First.terms r e c d (p x) (z x) (y x) i
  have u := Seen.products r (u:=f) (v:=g) (fun i => (k.snd.atIndex i).seen) (h d)
  rw [show Fintype.card First.Index = 4 by simp [First.Index]] at u
  exact u.seq (n:=1) fun b l t => (m.mono l).mul r
    (Seen.sum (u:=fun i x => f i x * g i x) t)

/-- Compute both payloads using ten field products (sec:packing). -/
lemma both_outputs (h : Terms a r e c p z y) (k : View a w)
    (m : Seen a (fun x => First.mark (w x).1 (z x))) :
    Can a (10*1) (fun b => Outputs b r e c p w z y) := by
  have u := Can.each (R:=fun d b => Seen b
    (fun x => First.payload r e c d (p x) (w x) (z x) (y x))) (one_output r e c h k m)
  rw [Fintype.card_bool] at u
  exact u
end

section
variable [Fintype F] [CharP F 2] (r : Root F)
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
variable {y : X → F} {w : X → First.Weight F}

/-- One four-cell interpolation table and two multiplication gates give all answer functions, so
this part fits in 32 pairs (sec:packing). -/
lemma interpolation (h : Tables a r e c p z) (k : View a w)
    (m : Seen a (fun x => First.mark (w x).1 (z x))) (t : Seen a y) :
    Can a (32) (fun b => Outputs b r e c p w z y) := by
  refine (values r t).seq (n:=26*1) ?_
  intro b l j
  refine (terms r e c (h.mono r e c l) j).seq (n:=10*1) ?_
  intro d u s
  exact both_outputs r e c s (k.mono (l.trans u)) (m.mono (l.trans u))

/-- Build both payloads with a shared grid selector and comparison tables (sec:packing). -/
lemma packed_values (v : ∀ i, Stored a (fun x => z x i)) (h : (pair e).Has a p)
    (m : Ready a r e p z) (k : View a w) (t : Seen a y) :
    Can a (2001) (fun b => Outputs b r e c p w z y) := by
  have u : View a z := View.fields fun i => (v i).seen
  refine ((compare r e c v h m).pair (grid r k.fst u)).seq (n:=32) ?_
  exact fun _ l f => interpolation r e c f.1 (k.mono l) f.2 (t.mono l)

end
end MIPStar.GapFormal.HalfGap.Cable
end
