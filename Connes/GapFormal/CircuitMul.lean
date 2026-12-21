import Connes.GapFormal.CircuitArray

/-! costpacked.tex. Three local discrepancies per allocated field (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Circuit
open Finset Lists
open SumTest (Record Cubic)
open Feed (Width)
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F X Y I J : Type} [Field F]

section

/-- The two equations and one legality row. The input cell index may also include earlier cells
for which no new residuals are charged. -/
structure Rules (F I T : Type) [Field F] where
  err : T → Fin 3 → (I → F) → F
  safe : ∀ t k, Formula (err t k)

namespace Rules
variable {R S T : Type} (r : Rules F I R)

/-- Require all local discrepancy equations to vanish. -/
def Holds (v : I → F) := ∀ t k, r.err t k v = 0

/-- Transport local equations to a new indexing of their inputs. -/
def move (p : I → J) : Rules F J R where
  err t k v := r.err t k (v ∘ p)
  safe t k := (r.safe t k).reindex p

/-- Combine two collections of equations on the same cells. -/
def both (s : Rules F I S) : Rules F I (R ⊕ S) where
  err := Sum.elim r.err s.err
  safe t k := by
    cases t with
    | inl i => exact r.safe i k
    | inr i => exact s.safe i k

/-- The combined equations enforce both original collections. -/
lemma both_iff (s : Rules F I S) (v : I → F) :
    (r.both s).Holds v ↔ r.Holds v ∧ s.Holds v := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨h,k⟩ (i|j)
    · exact h i
    · exact k j

/-- Assemble a dependent family of local equation systems. -/
def all {P : T → Type} (f : ∀ t, Rules F I (P t)) : Rules F I (Σ t, P t) where
  err j := (f j.1).err j.2
  safe j := (f j.1).safe j.2

/-- The assembled system holds exactly when every component holds. -/
lemma all_iff {P : T → Type} (f : ∀ t, Rules F I (P t)) (v : I → F) :
    (all f).Holds v ↔ ∀ t, (f t).Holds v :=
  ⟨fun h t i => h ⟨t,i⟩,fun h j => h j.1 j.2⟩

/-- Use identically zero tests for unrestricted entries. -/
def blank : Rules F I R where
  err _ _ _ := 0
  safe _ _ := Formula.const 0

end Rules

end

/-! Exact descriptions of raw and dependent cells (sec:packed). -/
section

/-- A complete local equation system for the image of a bank. -/
def Legal (a : Bank F X) :=
  ∃ r : Rules F a.I a.I, ∀ z, r.Holds z ↔ ∃ x, z = a.val x

/-- Given the values on the first bank, the equations force the second bank exactly. An honest
extension always satisfies them. -/
def Pins (a b : Bank F X) :=
  ∃ r : Rules F (a.I ⊕ b.I) b.I, ∀ x z,
    z ∘ Sum.inl = a.val x → (r.Holds z ↔ z ∘ Sum.inr = b.val x)

variable {a b c : Bank F X} {f g : X → F}

omit [Field F] in
/-- Split a vector equality on a disjoint union into its two restrictions. -/
lemma joined_iff (y : I → F) (z : J → F) (v : I ⊕ J → F) :
    v = Sum.elim y z ↔ v ∘ Sum.inl = y ∧ v ∘ Sum.inr = z := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨l,r⟩
    funext i
    cases i with
    | inl i => exact congrFun l i
    | inr i => exact congrFun r i

/-- Extending a legal bank by uniquely forced data preserves legality. -/
lemma Legal.extend (h : Legal a) (k : Pins a b) : Legal (a.join b) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := k
  refine ⟨(r.move Sum.inl).both s, fun z => ?_⟩
  rw [Rules.both_iff]
  change r.Holds (z ∘ Sum.inl) ∧ _ ↔ ∃ x, z = Sum.elim (a.val x) (b.val x)
  rw [u]
  constructor
  · rintro ⟨⟨x,l⟩,e⟩
    exact ⟨x,(joined_iff ..).mpr ⟨l,(v x z l).mp e⟩⟩
  · rintro ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,(v x _ rfl).mpr rfl⟩

/-- A bank realizing every assignment needs no nontrivial constraints. -/
lemma Legal.free (h : Function.Surjective a.val) : Legal a :=
  ⟨Rules.blank,fun z => ⟨fun _ => (h z).imp fun _ k => k.symm,fun _ _ _ => rfl⟩⟩

end

/-! costcircuit.tex. Sequential composition preserves forced values (sec:packing). -/
section
variable {a b c : Bank F X} {f g : X → F}

namespace Pins

/-- Compose forced extensions when the later one uses the earlier values. -/
lemma seq (h : Pins a b) (k : Pins (a.join b) c) : Pins a (b.join c) := by
  obtain ⟨r,u⟩ := h
  obtain ⟨s,v⟩ := k
  let p : a.I ⊕ b.I → a.I ⊕ b.I ⊕ c.I := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let q : (a.I ⊕ b.I) ⊕ c.I → a.I ⊕ b.I ⊕ c.I := Sum.elim p (Sum.inr ∘ Sum.inr)
  refine ⟨(r.move p).both (s.move q),fun x z hz => ?_⟩
  rw [Rules.both_iff]
  change r.Holds (z ∘ p) ∧ s.Holds (z ∘ q) ↔ z ∘ Sum.inr = Sum.elim (b.val x) (c.val x)
  rw [u x _ hz,joined_iff]
  exact and_congr_right fun l => v x _ ((joined_iff ..).mpr ⟨hz,l⟩)

/-- Extra intact cells are harmless. -/
lemma larger (h : Pins a c) (k : a ≤ b) : Pins b c := by
  obtain ⟨r,u⟩ := h
  obtain ⟨p,hp⟩ := k
  refine ⟨r.move (Sum.map p id),fun x z hz => u x _ ?_⟩
  change (z ∘ Sum.inl) ∘ p = _
  rw [hz,hp]

/-- Combine two independently forced extensions of a common bank. -/
lemma parallel (h : Pins a b) (k : Pins a c) : Pins a (b.join c) :=
  h.seq (k.larger (Bank.left ..))

end Pins
end

/-! Parallel allocation over a finite index type (sec:packing). -/
section
variable [Fintype I] (d : I → Bank F X)

/-- Allocate the dependent union of a finite family of banks. -/
def family : Bank F X where
  I := Σ i, (d i).I
  val x j := (d j.1).val x j.2

omit [Field F] in
/-- The cell count of a family is the sum of the component counts. -/
lemma count_family : (family d).count = ∑ i, (d i).count := Fintype.card_sigma

omit [Field F] in
/-- Select any component from the family bank. -/
lemma included (i : I) : d i ≤ family d := ⟨fun j => (⟨i,j⟩ : Σ k, (d k).I),fun _ => rfl⟩

/-- Independent forced extensions assemble into a forced family. -/
lemma Pins.all {a : Bank F X} (h : ∀ i, Pins a (d i)) : Pins a (family d) := by
  choose r hr using h
  let p (i : I) : a.I ⊕ (d i).I → a.I ⊕ (family d).I :=
    Sum.map id (fun j => (⟨i,j⟩ : Σ k, (d k).I))
  refine ⟨Rules.all (fun i => (r i).move (p i)),fun x z hz => ?_⟩
  rw [Rules.all_iff]
  constructor
  · intro k
    funext j
    exact congrFun ((hr j.1 x (z ∘ p j.1) hz).mp (k j.1)) j.2
  intro k i
  exact (hr i x (z ∘ p i) hz).mpr (funext fun t => congrFun k ⟨i,t⟩)

end

/-! Costed constructions with reusable outputs (sec:packing). -/
section

/-- Spend at most n additional cells to expose the observations P. Both old and new cells remain
available in larger circuits. -/
def Can (a : Bank F X) (n : ℕ) (P : Bank F X → Prop) :=
  ∃ b : Bank F X, Pins a b ∧ b.count ≤ n ∧ ∀ c, a ≤ c → b ≤ c → P c

variable {a b c : Bank F X} {f g : X → F}
variable {m n : ℕ} {P Q : Bank F X → Prop}

namespace Can

/-- Increase a storage allowance without losing the construction. -/
lemma cost (h : Can a m P) (k : m ≤ n) : Can a n P := by
  obtain ⟨b,r,l,t⟩ := h
  exact ⟨b,r,l.trans k,t⟩

/-- Weaken the required output property by implication. -/
lemma map (h : Can a n P) (k : ∀ b, a ≤ b → P b → Q b) : Can a n Q := by
  obtain ⟨b,r,l,t⟩ := h
  exact ⟨b,r,l,fun c u v => k c u (t c u v)⟩

/-- Reuse the construction from a bank containing the original cells. -/
lemma larger (h : Can a n P) (k : a ≤ b) : Can b n P := by
  obtain ⟨c,r,l,t⟩ := h
  exact ⟨c,r.larger k,l,fun d u v => t d (k.trans u) v⟩

/-- Obtain an already available property with zero extra storage. -/
lemma pure (h : ∀ b, a ≤ b → P b) : Can a 0 P := by
  let b : Bank F X := ⟨Empty,fun _ i => i.elim⟩
  refine ⟨b,⟨Rules.blank,fun _ _ _ => ?_⟩,?_,fun c k _ => h c k⟩
  · exact ⟨fun _ => funext fun i => Empty.elim i,fun _ _ _ => rfl⟩
  · simp [Bank.count,b]

/-- Compose two constructions with additive storage allowances. -/
lemma seq (h : Can a m P) (k : ∀ b, a ≤ b → P b → Can b n Q) : Can a (m+n) Q := by
  obtain ⟨b,r,l,t⟩ := h
  obtain ⟨c,s,g,f⟩ := k (a.join b) (Bank.left ..) (t _ (Bank.left ..) (Bank.right ..))
  refine ⟨b.join c,r.seq s,?_,fun z u v => ?_⟩
  · rw [Bank.count_join]
    exact Nat.add_le_add l g
  · exact f z (Bank.joined u ((Bank.left ..).trans v)) ((Bank.right ..).trans v)

end Can

end

/-! Parallel builds with shared inputs use additive storage (sec:packing). -/
variable {a b c : Bank F X} {f g : X → F}

section
variable {m n : ℕ} {P Q : Bank F X → Prop}

namespace Can

/-- Build two outputs in parallel with a common input. -/
lemma pair (h : Can a m P) (k : Can a n Q) : Can a (m+n) (fun b => P b ∧ Q b) := by
  obtain ⟨b,r,l,t⟩ := h
  obtain ⟨c,s,g,f⟩ := k
  refine ⟨b.join c,r.parallel s,?_,fun z u v =>
    ⟨t z u ((Bank.left ..).trans v),f z u ((Bank.right ..).trans v)⟩⟩
  rw [Bank.count_join]
  exact Nat.add_le_add l g

variable [Fintype I] {R : I → Bank F X → Prop}

/-- Combine indexed builds with their individual cell budgets. -/
lemma all {p : I → ℕ} (h : ∀ i, Can a (p i) (R i)) :
    Can a (∑ i, p i) (fun b => ∀ i, R i b) := by
  choose d hd k t using h
  refine ⟨family d,Pins.all d hd,?_,fun b u v i => t i b u ((included d i).trans v)⟩
  rw [count_family]
  exact sum_le_sum fun i _ => k i

/-- Combine equal-cost builds using the size of the index type. -/
lemma each (h : ∀ i, Can a n (R i)) :
    Can a (Fintype.card I * n) (fun b => ∀ i, R i b) := by
  simpa only [sum_const,card_univ,smul_eq_mul] using all (p:=fun _ => n) h

/-- Realize a bounded construction as a legal extension of the input bank. -/
lemma run (h : Can a n P) (ha : Legal a) :
    ∃ b, Legal b ∧ b.count ≤ a.count + n ∧ a ≤ b ∧ P b := by
  obtain ⟨b,r,l,t⟩ := h
  exact ⟨a.join b,ha.extend r,(Bank.count_join a b).trans_le (Nat.add_le_add_left l _),
    Bank.left ..,t _ (Bank.left ..) (Bank.right ..)⟩

end Can
end

/-! A cell with a forced value makes its first three powers available (sec:packed). -/
section

/-- The value occurs as an individual cell. -/
def Stored (a : Bank F X) (f : X → F) := ∃ i, ∀ x, a.val x i = f x

namespace Stored
omit [Field F] in
/-- Stored cells remain available after enlargement. -/
lemma mono (h : Stored a f) (k : a ≤ b) : Stored b f := by
  obtain ⟨i,t⟩ := h
  obtain ⟨p,s⟩ := k
  exact ⟨p i,fun x => (congrFun (s x) i).trans (t x)⟩

/-- A stored value can be read by a cubic formula. -/
lemma seen (h : Stored a f) : Seen a f := by
  obtain ⟨i,t⟩ := h
  exact (Seen.read a i).congr t

/-- Read an allowed power of a stored value. -/
lemma pow (h : Stored a f) (k : Fin 4) : Seen a (fun x => f x ^ k.val) := by
  obtain ⟨i,t⟩ := h
  exact (Seen.power a i k).congr fun x => by rw [t]

/-- Read the square of a stored value. -/
lemma sq (h : Stored a f) : Seen a (fun x => f x ^ 2) := h.pow 2
/-- Read the cube of a stored value. -/
lemma cube (h : Stored a f) : Seen a (fun x => f x ^ 3) := h.pow 3
end Stored

/-- Allocate one cell holding a specified field expression. -/
def single (f : X → F) : Bank F X where
  I := Unit
  val x _ := f x

/-- A function of one symbol, admissible at every cell index. -/
def Unary (p : F → F) := ∀ {I : Type} (i : I), Formula (fun v => p (v i))

end

/-! Two equations can force one new cell. -/

/-- Use two determining equations to force a single new value (sec:packing). -/
theorem gate (h : Seen a f) (k : Seen a g) {p q : F → F} (u : Unary p) (v : Unary q)
    (w : X → F) (eqn : ∀ x z, p z = f x ∧ q z = g x ↔ z = w x) :
    Can a 1 (fun b => Stored b w) := by
  obtain ⟨r,hr,er⟩ := h
  obtain ⟨s,hs,es⟩ := k
  let t : Rules F (a.I ⊕ Unit) Unit := {
    err := fun _ i z => if i = 0 then p (z (.inr ())) - r (z ∘ Sum.inl)
      else q (z (.inr ())) - s (z ∘ Sum.inl)
    safe := by
      intro _ i
      by_cases e : i = 0
      · simp only [e,if_true]
        exact (u _).sub (hr.reindex _)
      · simp only [if_neg e]
        exact (v _).sub (hs.reindex _) }
  refine ⟨single w,⟨t,?_⟩,by simp [Bank.count,single],fun b _ hb =>
    Stored.mono (a:=single w) ⟨(),fun _ => rfl⟩ hb⟩
  intro x z l
  have e : t.Holds z ↔ p (z (.inr ())) = f x ∧ q (z (.inr ())) = g x := by
    simp only [Rules.Holds,t,l,er,es]
    constructor
    · exact fun k => ⟨sub_eq_zero.mp (k () 0),sub_eq_zero.mp (k () 1)⟩
    · rintro ⟨h,k⟩ _ i
      rw [h,k,sub_self,sub_self,ite_self]
  rw [e,eqn]
  exact ⟨fun h => funext fun _ => h,fun h => congrFun h ()⟩

/-- Store an available expression in one additional cell (sec:packing). -/
lemma Seen.store (h : Seen a f) : Can a 1 (fun b => Stored b f) :=
  gate h h (p:=id) (q:=id) (fun i => Formula.entry i) (fun i => Formula.entry i) f
    (fun _ _ => and_self_iff)

/-! Recover the bilinear product from four unary cubics (sec:packing). -/
section
variable [CharP F 2] (r : First.Root F)

omit [CharP F 2] in
/-- Isolate the mixed cubic monomial by subtracting two scaled cubic differences. -/
private lemma identity (z x y : F) :
    z^2*((x+y)^3 - x^3 - y^3) - ((x+z*y)^3 - x^3 - z^3*y^3) =
      (z^2-z)*3*(x^2*y) := by ring

/-- Recover a square times a linear factor using unary cubes. -/
lemma product (x y : F) :
    r.val^2*((x+y)^3 - x^3 - y^3) - ((x+r.val*y)^3 - x^3 - r.val^3*y^3) = x^2*y := by
  have h : r.val^2-r.val = 1 := by
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_right (First.cancel r.val),r.relation]
  have k : (3:F) = 1 := by
    linear_combination First.cancel (1:F)
  rw [identity,h,k,one_mul,one_mul]

variable [Fintype F]

/-- Choose the square root from the inverse of Frobenius. -/
def half (x : F) : F :=
  (Finite.injective_iff_surjective.mp (frobenius F 2).injective x).choose

/-- The chosen value squares to its input. -/
lemma half_sq (x : F) : half x ^ 2 = x :=
  (Finite.injective_iff_surjective.mp (frobenius F 2).injective x).choose_spec

/-- Force the square root of an available field expression in a single cell. -/
lemma Seen.root (h : Seen a f) : Can a 1 (fun b => Stored b (fun x => half (f x))) := by
  refine gate h h (p:=fun y => y^2) (q:=fun y => y^2) (fun i => Formula.power i 2)
    (fun i => Formula.power i 2) _ ?_
  intro x z
  rw [and_self]
  exact ⟨fun he => (frobenius F 2).injective (he.trans (half_sq _).symm),
    fun he => he.symm ▸ half_sq _⟩

end

/-! Four-cell field multiplication. -/
variable [CharP F 2] [Fintype F] (r : First.Root F)

include r in
/-- The raw square root and the second input are shared by the two cubes (sec:packing). -/
lemma Seen.mul (h : Seen a f) (k : Seen a g) :
    Can a 4 (fun b => Seen b (fun x => f x * g x)) := by
  refine (h.root.pair k.store).seq (n:=2) ?_
  rintro b _ ⟨s,t⟩
  have u := (s.seen.add t.seen).store
  have v := (s.seen.add (t.seen.scale r.val)).store
  refine (u.pair v).map ?_
  rintro c l ⟨i,j⟩
  have x := (s.mono l).cube
  have y := (t.mono l).cube
  refine ((((i.cube.sub x).sub y).scale (r.val^2)).sub
    ((j.cube.sub x).sub (y.scale (r.val^3)))).congr fun z => ?_
  rw [product,half_sq]

include r in
/-- Compute a family of field products with four additional cells per product (sec:packing). -/
lemma Seen.products {u v : I → X → F} [Fintype I]
    (h : ∀ i, Seen a (u i)) (k : ∀ i, Seen a (v i)) :
    Can a (Fintype.card I * 4) (fun b => ∀ i, Seen b (fun x => u i x * v i x)) :=
  Can.each (R:=fun i b => Seen b (fun x => u i x * v i x))
    (fun i => (h i).mul r (k i))

end MIPStar.GapFormal.ScalePrice.Circuit
