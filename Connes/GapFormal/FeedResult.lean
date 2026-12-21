import Connes.GapFormal.FeedGeom

/-! sec:packed. The sampler on the padded and repeated seed. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)
open Finset
open scoped Classical

section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

section
variable {F : Type} [Field F] (d : Control F) (i : Side)

/-- Read the details using only the local filler block. -/
def focus : Access F (Details F) (Geo F × Fill F) where
  get := LinearMap.id.prodMap
    ((side i).get.comp (LinearMap.fst F (Sides (Fill F)) (ExtraPad F)))
  put := LinearMap.id.prodMap
    ((LinearMap.inl F (Sides (Fill F)) (ExtraPad F)).comp (side i).put)
  back y := by simp only [LinearMap.prodMap_apply,LinearMap.comp_apply,
    LinearMap.fst_apply,LinearMap.inl_apply,LinearMap.id_apply,Access.back]

/-- Choose the last access from the pilot, direction and type bit. -/
def third (x : F) (y : Info F) : Access F (Details F) (Geo F × Pad F) :=
  (focus i).down (geometry (play d x) (bit d y.2) y.1)

/-- Three-block sampler producing one visible slot prompt. -/
def one : Plan F (Prompt F) (Vault F) := triple (pilot i) (second d i) (third d i)

/-- Index the 65536 intermediate coordinates. -/
abbrev J := Fin 65536
/-- Independent padded seeds of all intermediate slots. -/
abbrev Board (F : Type) := J → Vault F
/-- Complete question of the intermediate product. -/
abbrev Query (F : Type) := J → Prompt F
/-- Complete reply to the intermediate product. -/
abbrev Reply (F : Type) := J → Answer F

/-- Apply the same three-block order across the whole product. -/
def plan := copies (one d i) J

/-- The repeated sampler satisfies the block comparison requirements. -/
lemma pieces : Bell.Blocks (plan d i) := many _ (blocks _ _ _) _

/-! costfirst.tex. Recovering the exact private filler and coincident prefix fields (sec:intermediate). -/
section

omit [Field F] in
/-- Identify geometry data from the individual fields. -/
lemma geo_ext {x y : Geo F} (a : x.1.1 = y.1.1) (b : x.1.2 = y.1.2)
    (c : x.2.1 = y.2.1) (d : x.2.2.1 = y.2.2.1) (e : x.2.2.2 = y.2.2.2) :
    x = y := Prod.ext (Prod.ext a b) (Prod.ext c (Prod.ext d e))

/-- The linear prefix mask gives precisely the filled prefix vector. -/
lemma pref (j : Step) (z w : V F) :
    before j z + (w - before j w) = extendPast j (past j z) w := by
  funext k
  by_cases h : k < j
  · rw [extendPast,dif_pos (show k.val < j.val from h)]
    simp [before,h,past]
  rw [extendPast,dif_neg (show ¬k.val < j.val from h)]
  simp [before,h]

/-- Linear geometry exposure agrees with the actual local masking rule. -/
lemma expose_eq (s : Shared F) (v : Private F) :
    (expose (play d v.1) (bit d (flag d s v)) (raw v) (s.2,v.2.2)).1 =
      cover d s v := by
  unfold cover flag
  cases e : play d v.1 with
  | line =>
    cases b : bit d s.1.1 <;> apply geo_ext <;>
      simp [expose,mask,pick,onLine,Slot.single,Arc.key,Slot.insert,through,bearing,Slot.fill]
  | full => simp [expose,mask,onLine]
  | prior j =>
    apply geo_ext <;> simp [expose,mask,onLine,masked,Slot.fill,pref]
  | skip => simp [expose,mask,onLine,Slot.fill]

end

/-! Identification with the question sampler of the slot game (sec:intermediate). -/

omit [Field F] in
/-- The adaptive flag selector recovers the visible flag. -/
lemma flag_eq (s : Shared F) (v : Private F) :
    byMode (play d v.1) s.1 v.2.1.2 = flag d s v := by
  unfold flag
  cases play d v.1 <;> rfl

/-- The one-slot sampler agrees with the original question function. -/
lemma actual_ask (v : Vault F) : (one d i).ask v = ask d i (seed v) := by
  let s := (seed v).1
  let x := Slot.take i (seed v)
  let y := byMode (play d x.1) s.1 x.2.1.2
  have e : (one d i).ask v = (x.1,(raw x,y),
      expose (play d x.1) (bit d y) (raw x) (s.2,x.2.2)) := by
    dsimp only [y,x,s]
    cases i <;> rfl
  rw [e,show y = flag d s x from flag_eq d s x]
  exact congrArg (fun z => (x.1,(raw x,flag d s x),z,Slot.tail x)) (expose_eq d s x)

/-- Every coordinate of the repeated sampler is the specified physical prompt. -/
lemma question (s : Board F) (j : J) : (plan d i).ask s j = ask d i (seed (s j)) :=
  actual_ask d i _

end

/-! Pushforward of the product of uniform seed measures (sec:intermediate). -/
section
variable {S X Y A B : Type} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]

/-- Factor a product of coordinate observables under the uniform function law. -/
lemma multipoint {J : Type} [Fintype J] [DecidableEq J] (f : J → S → ℝ) :
    (U (J → S)).E (fun u => ∏ j, f j (u j)) = ∏ j, (U S).E (f j) := by
  simp only [Draw.E,Draw.uniform,← mul_sum,← Fintype.prod_sum,Fintype.card_fun,
    Nat.cast_pow,← inv_pow,prod_mul_distrib,prod_const,card_univ]

/-- Indicator that both generated questions have prescribed values. -/
def hit (x x' : X) (y y' : Y) : ℝ := if x = x' then (if y = y' then 1 else 0) else 0

omit [Fintype X] [Fintype Y] in
/-- Coordinatewise hits multiply to the single event of matching both vectors. -/
lemma all_hit {J : Type} [Fintype J] (x u : J → X) (y v : J → Y) :
    (∏ j, hit (x j) (u j) (y j) (v j)) = hit x u y v := by
  by_cases e : x = u
  · subst u
    by_cases h : y = v
    · subst v
      simp [hit]
    rw [hit,if_pos rfl,if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [hit,hi])
  rw [hit,if_neg e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  exact prod_eq_zero (mem_univ i) (by simp [hit,hi])

end

/-! The actual product-game mass on every pair of questions (sec:intermediate). -/
variable {S X Y A B : Type} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (G : Game X Y A B) (a : S → X) (b : S → Y)
    (h : ∀ f, avg G f = (U S).E (fun s => f (a s) (b s))) {n : ℕ}

include h

omit [Fintype A] [Fintype B] in
/-- Recover the weight of an individual question pair from the seed law. -/
lemma atom (x : X) (y : Y) :
    G.μ x y = (U S).E (fun s => hit x (a s) y (b s)) := by
  rw [← h (fun u v => hit x u y v)]
  simp [avg,hit]

/-- Compute a product game's question weights using a vector of independent seeds. -/
lemma atoms (x : Fin n → X) (y : Fin n → Y) :
    (G.pow n).μ x y = (U (Fin n → S)).E (fun s =>
      hit x (fun i => a (s i)) y (fun i => b (s i))) := by
  rw [Game.μ_pow]
  simp_rw [atom G a b h]
  rw [← multipoint (fun i s => hit (x i) (a s) (y i) (b s))]
  exact Draw.cong (U (Fin n → S)) fun s => all_hit x (fun i => a (s i)) y (fun i => b (s i))

/-- Express arbitrary product-game averages with the generated questions. -/
theorem generated (f : (Fin n → X) → (Fin n → Y) → ℝ) :
    avg (G.pow n) f = (U (Fin n → S)).E (fun s => f (a ∘ s) (b ∘ s)) := by
  simp only [avg,atoms G a b h,← Draw.scale',← Draw.sum]
  apply Draw.cong
  intro s
  simp [hit,Function.comp_def]

end

/-! sec:packed. The board realizes the old question law exactly. -/
section
set_option maxRecDepth 2048
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] [Fintype F]
variable [CharP F 2] [Algebra (ZMod 2) F] (r : Root F) (e : Frame F) (c : Check)
variable (d : Control F)

/-- The padded seed produces the actual one-slot question law. -/
lemma draw (v : Prompt F → Prompt F → ℝ) :
    avg (First.Slot.game r e c d) v =
      (U (Vault F)).E (fun s => v ((one d false).ask s) ((one d true).ask s)) := by
  rw [First.Slot.draw,← Wire.uniform_equiv (reorder F).symm]
  conv_rhs => rw [Wire.uniform_prod]
  simp only [actual_ask,seed,Equiv.apply_symm_apply,Draw.const]

/-- The two repeated samplers produce the full intermediate distribution. -/
lemma prior : StagePlay.Law (plan d false) (plan d true) (intermediate r e c d) :=
  generated _ _ _ (draw r e c d)

/-- The intermediate game's total question weight is nonzero. -/
lemma nonzero : (intermediate r e c d).total ≠ 0 := by
  rw [intermediate,Game.total_pow,First.Slot.total,one_pow]
  exact one_ne_zero

/-! sec:packed. The two data summaries use only each local seed. -/

/-- Vector of three-field comparisons across all intermediate coordinates. -/
abbrev Receipt (F : Type) := J → Triple F

/-- Read one side's comparison summary from the seed and reply. -/
def report (i : Side) (s : Board F) (a : Reply F) : Receipt F :=
  fun j => let z := actual r e c d (seed (s j))
           if i then z.2 (a j) else z.1 (a j)

/-- Equality of the two summary vectors is exactly the old product verifier. -/
lemma reads : StagePlay.Reads (plan d false) (plan d true)
    (report r e c d false) (report r e c d true) (intermediate r e c d) := by
  intro s a b
  simp only [intermediate,Game.pow,First.Slot.game,First.Slot.cell,question,First.Slot.visible_at,
    decide_eq_true_eq,report,funext_iff,Bool.false_eq_true,if_false,if_true]

end

/-! costpacked.tex. Counting field coordinates by cardinality (sec:packed). -/
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

section

/-- An equality of cardinalities, used also to choose linear coordinate systems. -/
def Width (F A : Type) [Fintype F] [Fintype A] (n : ℕ) :=
  Fintype.card A = Fintype.card F ^ n

namespace Width
variable {F A B : Type} [Fintype F] [Fintype A] [Fintype B] {m n : ℕ}

/-- One field element has width one in field coordinates. -/
lemma unit : Width F F 1 := (pow_one _).symm

/-- Product widths add. -/
lemma pair (a : Width F A m) (b : Width F B n) : Width F (A × B) (m+n) := by
  unfold Width at *
  rw [Fintype.card_prod,a,b,pow_add]

/-- A vector's width is its length times its entry width. -/
lemma vec [DecidableEq B] (a : Width F A m) (b : Fintype.card B = n) :
    Width F (B → A) (m*n) := by
  unfold Width at *
  rw [Fintype.card_fun,a,b,pow_mul]

/-- An array of field entries has width equal to its length. -/
lemma arr (n : ℕ) : Width F (Fin n → F) n :=
  by rw [Width,Fintype.card_fun,Fintype.card_fin]

/-- Compute the field width of an old quadratic address. -/
lemma addr : Width F (First.Addr F) 171 := Power.Seed.size

/-- A selector point and linear weights occupy 157 field entries. -/
lemma weight : Width F (First.Weight F) 157 :=
  (arr 153).pair (show Width F (First.Index → F) (1*4) from unit.vec (by
    simp [First.Index]))

/-- All the shared geometry fields occupy 721 entries. -/
lemma geo : Width F (Geo F) 721 :=
  (addr.pair addr).pair (weight.pair ((arr 153).pair (arr 69)))

end Width

end

/-! Field counts for the three blocks, prompts and answers (sec:packed). -/
namespace Width

variable {F : Type} [Fintype F]

/-- A direction record uses 154 field entries. -/
lemma info : Width F (Info F) 154 := (arr 153).pair unit

/-- The second block uses 310 entries. -/
lemma flags : Width F (Flags F) 310 := (unit.pair unit).pair (info.pair info)

/-- Each private filler uses 746 entries. -/
lemma fill : Width F (Fill F) 746 := unit.pair (geo.pair (arr 24))

/-- The last sampling block uses 2388 entries. -/
lemma details : Width F (Details F) 2388 := geo.pair ((fill.pair fill).pair (arr 175))

/-- A padded seed uses 2700 field entries. -/
lemma vault : Width F (Vault F) 2700 := (unit.pair unit).pair (flags.pair details)

/-- All 65536 padded seeds use 176947200 entries. -/
lemma board : Width F (Board F) 176947200 := vault.vec (Fintype.card_fin 65536)

/-- A physical prompt uses 900 entries. -/
lemma prompt : Width F (Prompt F) 900 := unit.pair (info.pair (geo.pair (arr 24)))

/-- A physical reply uses 460 entries. -/
lemma answer : Width F (Answer F) 460 := arr 460

/-- Each comparison triple uses three field entries. -/
lemma receipt : Width F (Triple F) 3 := (unit.pair unit).pair unit

end Width

/-! sec:packed. The complete game one step before the record reduction. -/
set_option maxRecDepth 2048

section

/-- Parameters shared by both endpoints and the verifier. -/
structure Front (F K : Type) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] where
  r : Root F
  e : Frame F
  c : Check
  d : Control F
  G : Design F (Board F)
  p : Pairing F (Board F)
  h : Second.Names K

variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

/-- Uncompressed fine answer with an old reply. -/
abbrev Raw (F : Type) := StagePlay.Answer (Query F) (Board F) (Reply F)
/-- All fine answers of the second quadratic power. -/
abbrev Book (F K : Type) := Second.Point K → Raw F

namespace Front
/-- Read the old summaries using the chosen first-game data. -/
def read := report w.r w.e w.c w.d

/-- Finite independent-question game built from the two samplers. -/
def base := StagePlay.free w.G w.p (plan w.d false) (plan w.d true)
  (w.read false) (w.read true)

/-- All-site game before storage exceptions. -/
def complete := Second.full w.h w.G w.p (plan w.d false) (plan w.d true)
  (w.read false) (w.read true)

/-- Game with an automatic pass on overfull addresses. -/
def packed : Game (Second.X K) (Second.Y K) (Book F K) (Book F K) :=
  Second.packed w.h w.G w.p (plan w.d false) (plan w.d true) (w.read false) (w.read true)

/-- The capped game has independent uniform questions. -/
lemma free : Power.Free w.packed := Second.free _ _ _ _ _ _ _

/-- The capped game's total question weight is nonzero. -/
lemma total : w.packed.total ≠ 0 := (Second.total _ _ _ _ _ _ _).trans_ne one_ne_zero

end Front

end

/-! Gap and mirrors before encoding, with the instantiated sampler. -/
variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
    [Field K] [Fintype K] (w : Front F K)

namespace Front

/-- Even before the exceptions, a synchronous strategy produces every comparison (sec:packed). -/
theorem honest : Mirrors w.complete.V :=
  Second.perfect w.h w.G w.p (plan w.d false) (plan w.d true)
    (w.read false) (w.read true) (intermediate w.r w.e w.c w.d)
    (pieces w.d false) (pieces w.d true) (reads w.r w.e w.c w.d)
    (joint_mirrors w.r w.e w.c w.d w.G.q)

/-- A finite value bound on the actual checks, including the budget exceptions (sec:packed). -/
theorem finite : w.packed.qValue ≤ 1-975/1000 :=
  Second.gap w.h w.G w.p (plan w.d false) (plan w.d true)
    (w.read false) (w.read true) (intermediate w.r w.e w.c w.d)
    (prior w.r w.e w.c w.d) (reads w.r w.e w.c w.d)
    (nonzero w.r w.e w.c w.d) (repeated w.r w.e w.c w.d w.G.q).2.le

end Front

end MIPStar.GapFormal.ScalePrice.Feed
