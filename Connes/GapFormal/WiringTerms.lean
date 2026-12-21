import Connes.GapFormal.CircuitFull

/-! costcircuit.tex. Address storage with all 171 coefficients in binary (sec:packing). -/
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
variable [Fintype F] [Algebra (ZMod 2) F] (e : Frame F)

section

/-- Count the seventeen position coordinates. -/
lemma axes : Fintype.card Axis = 17 := by rw [Fintype.card_option,Fintype.card_fin]

/-- Count the 153 unordered quadratic monomials including diagonal pairs. -/
lemma pairs : Fintype.card (Sym2 Axis) = 153 := by
  rw [Sym2.card,axes]
  decide

/-- Allocate binary coordinates for a family of field elements. -/
def group [Fintype I] {n : ℕ} (k : Fintype.card I = n) : Input F (I → F) (n*18) where
  bank := (Input.vec I (Input.bits e)).bank
  legal := (Input.vec I (Input.bits e)).legal
  count := (Input.vec I (Input.bits e)).count.trans_eq (by rw [k])

omit [Fintype F] in
/-- The grouped binary layout permits all linear observations. -/
lemma group_full [Fintype I] {n : ℕ} (k : Fintype.card I = n) : (group e k).Full :=
  (Input.full_bits e).vec (I:=I)

omit [Fintype F] in
/-- Access the bits of any entry of the grouped layout. -/
lemma group_at [Fintype I] {n : ℕ} {k : Fintype.card I = n} {y : X → I → F}
    (h : (group e k).Has a y) (i : I) : Unpacked e a (fun x => y x i) :=
  Input.unpacked (Input.vec_at (Input.bits e) h i)

/-- Store all 171 coefficients of a quadratic address by their bits. -/
def word : Input F (Addr F) (171*18) :=
  (Input.bits e).prod ((group e axes).prod (group e pairs))

omit [Fintype F] in
/-- The complete binary address layout supports every linear observation. -/
lemma word_full : (word e).Full :=
  (Input.full_bits e).prod ((group_full e axes).prod (group_full e pairs))

end

/-! costpacked.tex. Mixed 2,700-field data seed and 460-field old answer (sec:packed). -/

/-- Binary layouts for both old addresses. -/
def pair : Input F (Pair F) (342*18) := (word e).prod (word e)

/-- Shared data using binary addresses and direct field coordinates elsewhere. -/
def shared : Input F (Geo F) (721+17*342) :=
  (pair e).prod ((Input.fields Width.weight).prod
    ((Input.free (Fin 153)).prod (Input.free (Fin 69))))

/-- Store both pilots in binary. -/
def pilots : Input F (Sides F) 36 := (Input.bits e).prod (Input.bits e)

/-- Store the two common flags in binary and both direction records in field coordinates. -/
def flags : Input F (Flags F) (310+17*2) :=
  (pilots e).prod (Input.fields (Width.info.pair Width.info))

/-- Layout for the shared geometry and privately filled data. -/
def details : Input F (Details F) (2388+17*342) :=
  (shared e).prod (Input.fields ((Width.fill.pair Width.fill).pair (Width.arr 175)))

/-- Assemble the padded seed layout from its three blocks. -/
def vault : Input F (Vault F) (2700+17*346) :=
  (pilots e).prod ((flags e).prod (details e))

/-- Store the seed together with an old 460-field reply. -/
def data : Input F (Vault F × Answer F) (2700+460+17*346) :=
  (vault e).prod (Input.free (Fin 460))

/-- All linear observations of the shared data are available. -/
lemma shared_full : (shared e).Full :=
  ((word_full e).prod (word_full e)).prod ((Input.full_fields Width.weight).prod
    ((Input.full_free _).prod (Input.full_free _)))

omit [Fintype F] in
/-- The pilot inputs support every linear observation. -/
lemma pilot_full : (pilots e).Full := (Input.full_bits e).prod (Input.full_bits e)

/-- The padded seed layout has full access. -/
lemma vault_full : (vault e).Full :=
  (pilot_full e).prod (((pilot_full e).prod
    (Input.full_fields (Width.info.pair Width.info))).prod
    ((shared_full e).prod
      (Input.full_fields ((Width.fill.pair Width.fill).pair (Width.arr 175)))))

/-- The combined seed and reply layout has full access. -/
lemma data_full : (data e).Full := (vault_full e).prod (Input.full_free _)

end

/-! Group the quadratic form into 153 inner and 17 outer products (sec:packing). -/
section
open Power (Tail mon tail)

/-- Choose an ordering for an unordered pair of coordinate indices. -/
lemma ordered (j : Sym2 Axis) : ∃ z : Axis × Axis, Sym2.mk z = j := by
  induction j using Sym2.inductionOn with
  | _ i j => exact ⟨(i,j),rfl⟩

/-- First index of the chosen ordering. -/
def left (j : Sym2 Axis) := (ordered j).choose.1
/-- Second index of the chosen ordering. -/
def right (j : Sym2 Axis) := (ordered j).choose.2

/-- Evaluate the unordered monomial using the chosen pair. -/
lemma mon_eq (x : Axis → F) (j : Sym2 Axis) : mon x j = x (right j) * x (left j) := by
  conv_lhs => rw [← (ordered j).choose_spec]
  rw [mul_comm]
  rfl

/-- Collect terms with a common outer coordinate. -/
def inside (d : Tail Axis F) (x : Axis → F) (i : Axis) :=
  d.1 i + ∑ j : Sym2 Axis, if left j = i then d.2 j * x (right j) else 0

/-- Rewrite the quadratic tail as seventeen outer products. -/
lemma regroup (d : Tail Axis F) (x : Axis → F) :
    tail d x = ∑ i, inside d x i * x i := by
  simp only [tail,Power.linear,inside,add_mul,sum_add_distrib,Finset.sum_mul]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [mon_eq,← mul_assoc]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]

end

/-! Paying for the grouped quadratic in two layers. -/
section
open Power (Tail tail)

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
/-- Evaluate the grouped quadratic tail using 170 field products (sec:packing). -/
lemma eval_tail (l : ∀ i, Seen a (fun x => (d x).1 i))
    (k : ∀ j, Seen a (fun x => (d x).2 j)) (v : ∀ i, Seen a (fun x => z x i)) :
    Can a (170*4) (fun b => Seen b (fun x => tail (d x) (z x))) := by
  have h := Seen.products r (u:=fun j x => (d x).2 j) (v:=fun j x => z x (right j))
    k (fun j => v _)
  rw [pairs] at h
  refine h.seq (n:=17*4) ?_
  intro b hb u
  have q := Seen.products r (u:=fun i x => inside (d x) (z x) i) (v:=fun i x => z x i)
    (inside_seen (fun i => (l i).mono hb) u) (fun i => (v i).mono hb)
  rw [axes] at q
  refine q.map fun c _ j => ?_
  simp only [regroup]
  exact Seen.sum (u:=fun i x => inside (d x) (z x) i * z x i) j

end

/-! costfirst.tex. Free lifted coordinates and the 170-product value (sec:intermediate). -/
variable [Fintype F] [CharP F 2] (r : Root F)

section
variable [Algebra (ZMod 2) F] (e : Frame F) {z : X → V F} {p : X → Addr F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

section

omit [Fintype F] [CharP F 2] in
omit [Algebra (ZMod 2) F] in
/-- Compute either bit extractor from a stored input. -/
lemma split {f : X → F} (k : Stored a f) (i : Fin 2) :
    Seen a (fun x => splitBit r i (f x)) := by
  have l : Seen a (fun x => Root.low (f x)) := k.sq.add k.seen
  unfold splitBit
  by_cases h : i = 0
  · simp only [if_pos h]
    exact k.seen.add (l.scale r.val)
  simpa only [if_neg h] using l

omit [Fintype F] in
/-- Read a lifted coordinate as a linear combination of extracted bits. -/
lemma coord (v : ∀ i, Stored a (fun x => z x i)) (t : Fin 18) (i : Axis) :
    Seen a (fun x => liftCoord r e (z x) t i) :=
  Seen.sum (u:=fun j x => frob F t (e j) * input r (z x) i j)
    (fun j => (split r (v _) (First.part j).2).scale _)

/-- Evaluate one Frobenius lift using 170 field products. -/
lemma lifted (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p) (t : Fin 18) :
    Can a (170*4) (fun b => Seen b (fun x => First.value r e (p x) (z x) t)) := by
  have h := eval_tail r (d:=fun x => (liftAddr (p x) t).2) (z:=fun x => liftCoord r e (z x) t)
    (fun i => (group_at e k.snd.fst i).raised (frob F t))
    (fun i => (group_at e k.snd.snd i).raised (frob F t)) (coord r e v t)
  exact h.map fun _ l w => (((Input.unpacked k.fst).raised (frob F t)).mono l).add w

end

/-! All seven bits and all 128 word indicators share each quadratic (sec:packing). -/

/-- Require access to every question indicator for a given address and point. -/
def FlagsAt (a : Bank F X) (r : Root F) (e : Frame F) (p : X → Addr F) (z : X → V F) :=
  ∀ j, Seen a (fun x => First.flags r e (p x) (z x) j)

/-- Share the lifted quadratic evaluations across all 128 letter indicators. -/
lemma letters (v : ∀ i, Stored a (fun x => z x i)) (k : (word e).Has a p) :
    Can a ((3060+126)*4) (fun b => FlagsAt b r e p z) := by
  have u := Can.each (R:=fun t b => Seen b (fun x => First.value r e (p x) (z x) t))
    (lifted r e v k)
  rw [Fintype.card_fin] at u
  refine u.seq (n:=126*4) ?_
  intro b _ h
  let g (x : X) := pointBit r e (p x) (z x)
  have l (i) : Seen b (fun x => g x i) :=
    Seen.sum (u:=fun t x => frob F t (e.traceDual (seven i))*First.value r e (p x) (z x) t)
      (fun t => (h t).scale _)
  exact (patterns r (n:=6) (z:=g) (p:=4) (Or.inl rfl) l).map
    fun _ _ t i => t (Hash.rename.symm i)

variable {p' : X → Pair F}

/-- Fourteen letter extensions and their two indicator tables. -/
lemma tables (v : ∀ i, Stored a (fun x => z x i)) (k : (pair e).Has a p') :
    Can a ((6120+252)*4) (fun b =>
      FlagsAt b r e (fun x => (p' x).1) z ∧ FlagsAt b r e (fun x => (p' x).2) z) :=
  (letters r e v k.fst).pair (letters r e v k.snd)

end

/-! One product per first word per table component (sec:packing). -/
section
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable {y : X → F} {w : X → First.Weight F}

/-- Require all comparison tables for both roles, bits and candidate answers. -/
def Tables (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (z : X → V F) :=
  ∀ d i j, Seen a (fun x => tab r e c d i (p x) (z x) j)

/-- Compute one table entry with 128 field products. -/
lemma tab_one (l : FlagsAt a r e (fun x => (p x).1) z)
    (k : FlagsAt a r e (fun x => (p x).2) z) (d : Bool) (i : Fin 2) (j : Fin 4) :
    Can a (128*4) (fun b => Seen b (fun x => tab r e c d i (p x) (z x) j)) := by
  let t u (x : X) := ∑ v, First.flags r e (p x).2 (z x) v * ↑₂ (c.bit d i u v j)
  have h (u : Fin 128) : Seen a (t u) := by
    refine Seen.sum (u:=fun v x => First.flags r e (p x).2 (z x) v * ↑₂ (c.bit d i u v j))
      (fun v => ((k v).scale _).congr fun x => mul_comm _ _)
  have s := Seen.products r (u:=fun u x => First.flags r e (p x).1 (z x) u) (v:=t) l h
  exact s.map fun _ _ q => Seen.sum (u:=fun u x => First.flags r e (p x).1 (z x) u * t u x) q

/-- Compute all comparison tables from both sets of indicators. -/
lemma tab_all (l : FlagsAt a r e (fun x => (p x).1) z)
    (k : FlagsAt a r e (fun x => (p x).2) z) :
    Can a (2048*4) (fun b => Tables b r e c p z) := by
  let R (j : Bool × Fin 2 × Fin 4) b :=
    Seen b (fun x => tab r e c j.1 j.2.1 (p x) (z x) j.2.2)
  have h := Can.each (R:=R) (fun j => tab_one r e c l k j.1 j.2.1 j.2.2)
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_fin] at h
  exact h.map fun _ _ t d i j => t (d,i,j)

/-- Combine question evaluation and table construction with shared intermediate values. -/
lemma compare (v : ∀ i, Stored a (fun x => z x i)) (k : (pair e).Has a p) :
    Can a ((6120+2300)*4) (fun b => Tables b r e c p z) :=
  (tables r e v k).seq (n:=2048*4) fun _ _ h => tab_all r e c h.1 h.2

end

/-! Grid selector with n−1 multiplications and one fresh cell per sum. -/
section

include r in
/-- Multiply all entries of a nonempty array using one fewer product than entries (sec:packing). -/
lemma product {n : ℕ} {z : Fin (n+1) → X → F} (k : ∀ i, Seen a (z i)) :
    Can a (n*4) (fun b => Seen b (fun x => ∏ i, z i x)) := by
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
    Can a (153 + 152*4) (fun b => Seen b (fun x => mark (u x) (z x))) := by
  let t (i : Step) (x : X) := u x i + z x i
  have v := Can.each (R:=fun i b => Stored b (t i))
    (fun i => (((h.add k).atIndex i).seen.store))
  rw [Fintype.card_fin,mul_one] at v
  exact v.seq fun _ _ l => product r (n:=152) (z:=fun i x => 1+(t i x)^3)
    (fun i => (Seen.const _).add (l i).cube)

end

/-! Interpolated symbol indicators and the fourth power legality test (sec:packing). -/
section
variable {y : X → F}
variable [Algebra (ZMod 2) F]

/-- Make all answer selectors and the legality polynomial available. -/
def Values (a : Bank F X) (r : Root F) (y : X → F) :=
  (∀ j, Seen a (fun x => 1+(y x+r.sym j)^3)) ∧ Seen a (fun x => phi (y x))

include r in
omit [Algebra (ZMod 2) F] in
/-- Compute the fourth power test using two field products. -/
lemma fourth (h : Seen a y) : Can a 8 (fun b => Seen b (fun x => phi (y x))) := by
  refine (h.mul r h).seq (n:=4) fun b l s => ?_
  refine (s.mul r s).map fun c k t => (t.add ((h.mono l).mono k)).congr fun x => ?_
  unfold phi
  ring

/-- Compute the four answer indicators and legality test with twelve cells. -/
lemma values (h : Seen a y) : Can a 12 (fun b => Values b r y) := by
  let z (j : Fin 4) x := y x+r.sym j
  have u := Can.each (R:=fun j b => Stored b (z j))
    (fun j => (h.add (Seen.const (r.sym j))).store)
  exact (u.pair (fourth r h)).map fun _ _ k =>
    ⟨fun j => (Seen.const _).add (k.1 j).cube,k.2⟩

end

/-! The two player-specific comparisons and legality fields (sec:intermediate). -/
variable [Algebra (ZMod 2) F] (e : Frame F) (c : Check) {z : X → V F} {p : X → Pair F}
local notation "↑₂" => (algebraMap (ZMod 2) F)

variable {y : X → F} {w : X → First.Weight F}

/-- Reuse comparison tables in any larger bank. -/
lemma Tables.mono (h : Tables a r e c p z) (l : a ≤ b) : Tables b r e c p z :=
  fun d i j => (h d i j).mono l

omit [Fintype F] in
/-- Retain the available answer tests after enlarging the bank. -/
lemma Values.mono (h : Values a r y) (l : a ≤ b) : Values b r y :=
  ⟨fun i => (h.1 i).mono l,h.2.mono l⟩

/-- Require access to all comparison and legality terms for the two roles. -/
def Terms (a : Bank F X) (r : Root F) (e : Frame F) (c : Check)
    (p : X → Pair F) (z : X → V F) (y : X → F) :=
  ∀ d i, Seen a (fun x => First.terms r e c d (p x) (z x) (y x) i)

/-- Interpolate one answer summary using four field products. -/
lemma component (h : Tables a r e c p z) (k : Values a r y) (d : Bool) (i : Fin 2) :
    Can a (4*4) (fun b =>
      Seen b (fun x => First.summary r e c d i (p x) (z x) (y x))) := by
  let t j x := tab r e c d i (p x) (z x) j
  let l (j : Fin 4) x := 1+(y x+r.sym j)^3
  exact (Seen.products r (u:=t) (v:=l) (h d i) k.1).map
    fun _ _ v => Seen.sum (u:=fun j x => t j x * l j x) v

/-- Compute all terms for both roles with sixteen field products. -/
lemma terms (h : Tables a r e c p z) (k : Values a r y) :
    Can a (16*4) (fun b => Terms b r e c p z y) := by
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

end MIPStar.GapFormal.ScalePrice.Wiring
