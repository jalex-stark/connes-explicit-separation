import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.ChipPattern
import Connes.HalfGap.Game.ChipProducts
import Connes.HalfGap.Game.ChipRow
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.FolioJoint
import Connes.HalfGap.Game.FormValue
import Connes.HalfGap.Game.Interpolate
import Connes.HalfGap.Game.Local
import Connes.HalfGap.Game.MinorFlags
import Connes.HalfGap.Game.PanelBound
import Connes.HalfGap.Game.Size
import Connes.HalfGap.Game.SlotBits
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.WideCoarse

/-! A character takes one field element per basis vector of its own block. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable {A : Type} [AddCommGroup A] [Module F A] [Fintype A] [Fintype F]
variable {n : ℕ} (w : Width F A n)

def coefficients (l : Dual F A) (i : Fin n) :=
  l ((coords w).symm (Pi.single i 1))

lemma realizes : Function.Surjective (coefficients w) := by
  intro u
  let l : Dual F A := ∑ i : Fin n, u i • ((LinearMap.proj i).comp (coords w).toLinearMap)
  refine ⟨l,funext fun i => ?_⟩
  simp [coefficients,l,LinearMap.sum_apply,Pi.single_apply]

def character : Input F (Dual F A) n where
  bank := Input.singles (coefficients w)
  legal := Input.singles_legal _ (realizes w)
  single _ _ _ := rfl
  count := (Fintype.card_fin n).le

lemma know {l : X → Dual F A} (h : (character w).Has a l) : Knows a l :=
  basis (coords w) fun i => (Seen.read ((character w).bank.pull l) i).mono h
variable (i : Side)

def small : Width F (F × F × F) 3 := Width.unit.pair (Width.unit.pair Width.unit)

def last : Width F (Details F) 723 := Width.geo.pair (Width.unit.pair Width.unit)
end MIPStar.GapFormal.HalfGap.Desk
end

/-! Each restricted comparison sees only a prefix and one character block. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open ScalePrice.Feed (Access)
variable {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
variable (d : Feed.Control F) (i : Side) (j : Fin 3)

/-- The two blocks measured at a reference prompt. The first is in the question basis,
the second is in the character basis. -/
structure Part (F A B : Type) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (d : Feed.Control F) (i : Side) (j : Fin 3) where
  q : Access F (Prompt F) A
  v : Access F (Vault F) B
  kern : A → B →ₗ[F] B
  head : ∀ x, (Feed.one d i).head j x = q.put (q.get x)
  piece : ∀ x, (Feed.one d i).piece j x = v.put (v.get x)
  cut : ∀ x z, (Feed.one d i).cut j ((Feed.one d i).head j x) z =
    v.put (kern (q.get x) (v.get z))
variable {d i j} (s : Part F A B d i j)

def Present (a : Bank F X) (u : X → A × Dual F B) :=
  View a (fun x => (u x).1) ∧ Knows a (fun x => (u x).2) ∧
  Applied a (fun x => (u x).2) (fun x => s.kern (u x).1)

def Fits (n p : ℕ) :=
  ∃ l : Parcel F (A × Dual F B) n p 0, Present s l.bank id
variable {n p m : ℕ}

lemma enough (l : Input F (A × Dual F B) n)
    (h : View l.bank Prod.fst) (k : Knows l.bank Prod.snd)
    (g : Can l.bank p (fun b => Applied b Prod.snd (fun x => s.kern x.1)))
    (t : n+p*2 ≤ m) : Fits s m p := by
  obtain ⟨b,v,w⟩ := g.place l.legal l.parcel.room
  exact ⟨⟨b.bank,b.legal,b.room.more t (by simp) le_rfl⟩,h.mono v,k.mono v,w⟩
end MIPStar.GapFormal.HalfGap.Desk
end

/-! The three reference coordinates and their complementary projections. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
open ScalePrice.Feed (Access)
variable {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

def fst : Access F (A × B) A := ⟨LinearMap.fst ..,LinearMap.inl ..,fun _ => rfl⟩

def snd : Access F (A × B) B := ⟨LinearMap.snd ..,LinearMap.inr ..,fun _ => rfl⟩

def all : Access F A A := ⟨LinearMap.id,LinearMap.id,fun _ => rfl⟩
variable (d : Feed.Control F) (i : Side)

def smallQ : Access F (Prompt F) F := fst.down fst

def smallV : Access F (Vault F) (F × F × F) := fst.down ((side (!i)).pair all)

lemma opposite (u : F × F) : (Feed.first i).ker u =
    (side (F:=F) (!i)).put ((side (F:=F) (!i)).get u) := by
  cases i <;> simp [Feed.first,Feed.Partial.ker_app,Feed.Partial.full,side,Prod.ext_iff]

def pilot : Part F F (F × F × F) d i 0 where
  q := smallQ
  v := smallV i
  kern x := LinearMap.id.prodMap (Feed.select d x).ker
  head _ := rfl
  piece x := by
    change (((Feed.first i).ker x.1.1,x.1.2),0) = _
    rw [opposite]
    rfl
  cut x z := by
    simp only [Feed.one,Feed.adapt,Feed.firsts,Feed.chunkAt,Feed.kern,
      LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.zero_apply,
      LinearMap.id_apply,Feed.Partial.proj,map_zero]
    rw [opposite]
    rfl

def middle : Part F (F × F) (Flags F) d i 1 where
  q := fst
  v := snd.down fst
  kern x := (Feed.info d i x).ker
  head _ := rfl
  piece _ := rfl
  cut x z := by
    simp only [Feed.one,Feed.adapt,Feed.firsts,Feed.chunkAt,Feed.kern,
      LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.zero_apply,
      LinearMap.id_apply,map_zero]
    rfl

abbrev Previous (F : Type) := (F × F) × Info F

def large : Part F (Previous F) (Details F) d i 2 where
  q := all.pair fst
  v := snd.down snd
  kern x := (Feed.lastBlock d i x.1 x.2).ker
  head _ := rfl
  piece _ := rfl
  cut x z := by
    simp only [Feed.one,Feed.adapt,Feed.firsts,Feed.chunkAt,Feed.kern,
      LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.zero_apply,
      LinearMap.id_apply,map_zero]
    rfl
end MIPStar.GapFormal.HalfGap.Desk
end

/-! The two color-character pivots on the first reference. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}

def tap (x : Option Bool) : Feed.Partial F (F × F) F :=
  match x with
  | none => Feed.Partial.none
  | some j => Feed.first j

def mask2 (F : Type) [Field F] (x : Option Bool) : (F × F) →ₗ[F] (F × F) :=
  (enable F F (x ≠ some false)).prodMap (enable F F (x ≠ some true))

lemma tap_ker (x : Option Bool) : (tap (F:=F) x).ker = mask2 F x := by
  ext <;> rcases x with _|(_|_) <;>
    simp [mask2,tap,enable,Feed.first,Feed.Partial.ker_app,Feed.Partial.full,
      Feed.Partial.none,side]
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
lemma apply_tap {l : X → Dual F (F × F)} {u : X → Option Bool}
    (h : Knows a l) (k : Lookup a u) :
    Can a 2 (fun b => Applied b l (fun x => (tap (u x)).ker)) := by
  have g := enabled r Width.unit h.fst k (· ≠ some false)
  have f := enabled r Width.unit h.snd k (· ≠ some true)
  refine (g.pair f).map fun b _ v => ?_
  simp only [tap_ker,mask2]
  exact Applied.prod v.1 v.2

def control (t : Bool × Bool) := if t.1 then some t.2 else none
variable [Algebra (ZMod 2) F] (e : Frame F)
local notation "D" => booth e

include r in
lemma pilot_read {l : X → Dual F (F × F × F)} {p : X → F} (h : Knows a l)
    (k : Unpacked e a p) : Can a 516 (fun b => Applied b l
      (fun x => (LinearMap.id : F →ₗ[F] F).prodMap (Feed.select D (p x)).ker)) := by
  refine (Cable.keys r e k).seq (n:=6) ?_
  intro b hb w
  have t := (w.2.2.map Feed.live).pair r w.1
  rw [Fintype.card_bool] at t
  refine t.seq (n:=2) ?_
  intro c hc j
  refine (apply_tap r (h.snd.mono (hb.trans hc)) (j.map control)).map ?_
  intro g hg out
  have eq (x) : Feed.select D (p x) =
      tap (control (Feed.live (Feed.label D (p x)),Feed.index D (p x))) := by
    unfold Feed.select control
    split <;> rfl
  simp only [eq]
  exact Applied.prod ((h.fst.mono (hb.trans (hc.trans hg))).comp LinearMap.id) out

end MIPStar.GapFormal.HalfGap.Desk
end

/-! The smallest reference and the two pivot choices for the second. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (r : Root F)
    (e : Frame F) (i : Side)
local notation "D" => booth e

include r in
lemma first_fits : Fits (pilot D i) 1053 516 := by
  let m := (Input.bits e).prod (character small)
  have h := (Input.full_bits e).get m.has.fst
  have k := know small m.has.snd
  exact enough (pilot D i) m h k (pilot_read r e k (Input.unpacked m.has.fst)) le_rfl

def mark (x : F × F) := (Feed.live (Feed.label D x.1),Feed.isLine D x.2,Feed.indexB D x.1)

include r in
lemma mark_seen {p : X → F × F} (h : (Cable.flags e).Has a p) :
    Can a 584 (fun b => Lookup b (fun x => mark e (p x))) := by
  have z := Cable.keys r e (Input.unpacked h.fst)
  have y := Cable.colors r e (Input.unpacked h.snd)
  refine (z.pair y).seq (n:=12) ?_
  rintro b _ ⟨k,l⟩
  have t := l.pair r k.2.1
  rw [Fintype.card_bool] at t
  refine t.seq (n:=8) ?_
  intro c hc f
  have s := ((k.2.2.map Feed.live).mono hc).pair r f
  rw [Fintype.card_prod,Fintype.card_bool] at s
  exact s

def pickA (m : Cable.Markers) : Option Bool :=
  match Cable.groupTag m with
  | .line => some false
  | .rare => some true
  | .pass => none

def pickB (m : Cable.Markers) : Option Bool :=
  if Cable.groupTag m = .rare then some m.2.2 else none

omit [Fintype F] [CharP F 2] in
lemma lane (x : F × F) : Feed.lane D x = tap (pickA (mark e x)) := by
  unfold Feed.lane pickA
  have k : Feed.tag D x = Cable.groupTag (mark e x) := rfl
  rw [k]
  cases Cable.groupTag (mark e x) <;> rfl

omit [Fintype F] [CharP F 2] in
lemma orient (x : F × F) : Feed.orient D x = tap (pickB (mark e x)) := by
  unfold Feed.orient pickB
  have k : Feed.tag D x = Cable.groupTag (mark e x) := rfl
  rw [k]
  split <;> rfl
end MIPStar.GapFormal.HalfGap.Desk
end

/-! The flag reference needs only four conditional projections after the markers. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (r : Root F)
    (e : Frame F) (i : Side)
local notation "D" => booth e

lemma mid_mask (x : F × F) : (Feed.info D i x).ker =
    (Feed.Partial.full (side (F:=F) (A:=V F) i)).ker.prodMap
      ((tap (pickA (mark e x))).ker.prodMap (tap (pickB (mark e x))).ker) := by
  rw [Feed.info,lane,orient]
  rfl

include r in
lemma act_middle {l : X → Dual F (Flags F)} {p : X → F × F} (h : Knows a l)
    (k : (Cable.flags e).Has a p) :
    Can a 600 (fun b => Applied b l (fun x => (Feed.info D i (p x)).ker)) := by
  refine Can.cost (m:=584+4) ?_ (by decide)
  refine (mark_seen r e k).seq ?_
  intro b t w
  have j := apply_tap r (h.snd.fst.mono t) (w.map pickA)
  have f := apply_tap r (h.snd.snd.mono t) (w.map pickB)
  refine (j.pair f).map ?_
  rintro c u ⟨v,g⟩
  simp only [mid_mask]
  exact Applied.prod ((h.fst.mono (t.trans u)).comp _) (Applied.prod v g)

include r in
lemma second_fits : Fits (middle D i) 1546 600 := by
  let m := (Cable.flags e).prod (character Feed.flags)
  have h := (Cable.flags_full e).get m.has.fst
  have k := know Feed.flags m.has.snd
  exact enough (middle D i) m h k (act_middle r e i k m.has.fst) le_rfl
end MIPStar.GapFormal.HalfGap.Desk
end

/-! Read the stage and line-mask controls directly from the reference prefix. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (r : Root F)
    (e : Frame F) (i : Side)
local notation "D" => booth e

def priorData : Input F (Previous F) 225 :=
  (Cable.flags e).prod ((Input.free (Fin 153)).prod (Cable.flags e))

omit [Fintype F] [CharP F 2] in
lemma prefix_full : (priorData e).Full :=
  (Cable.flags_full e).prod ((Input.full_free _).prod (Cable.flags_full e))

def flags (p : Previous F) : Cable.Markers :=
  (Feed.live (Feed.label D p.1.1),Feed.isLine D p.1.2,Slot.bit (booth e).old p.2.2.2)

def format (p : Previous F) := Feed.mode D i p.1 p.2

def bit (p : Previous F) := Slot.bit (booth e).old p.2.2.1

omit [Fintype F] [CharP F 2] in
lemma exact_mode (p : Previous F) :
    (if Cable.prior i (flags e p) then Mode.prior (Feed.stage (Feed.label D p.1.1))
      else Cable.core i (flags e p)) = format e i p := by
  rw [format,Feed.mode,Cable.prior,Cable.core]
  have t : Feed.tag D p.1 = Cable.groupTag (flags e p) := rfl
  rw [t]
  cases Cable.groupTag (flags e p) <;> simp [flags]
  split_ifs <;> simp_all

include r in
lemma master {p : X → Previous F} (h : (priorData e).Has a p) :
    Can a 748 (fun b => Lookup b (fun x => format e i (p x)) ∧
      Lookup b (fun x => (kind (format e i (p x)),bit e (p x)))) := by
  have u := Cable.keys r e (Input.unpacked h.fst.fst)
  have v := Cable.colors r e (Input.unpacked h.fst.snd)
  have s := (Input.unpacked h.snd.snd.fst).flag r
  have t := (Input.unpacked h.snd.snd.snd).flag r
  refine ((u.pair v).pair (s.pair t)).seq (n:=176) ?_
  rintro b _ ⟨⟨k,m⟩,y,z⟩
  have l := m.pair r z
  rw [Fintype.card_bool] at l
  refine l.seq (n:=172) ?_
  intro c hc w
  have j := ((k.2.2.map Feed.live).mono hc).pair r w
  rw [Fintype.card_prod,Fintype.card_bool] at j
  refine j.seq (n:=164) ?_
  intro f hf g
  have o : Lookup f (fun x => flags e (p x)) := g
  refine (Cable.read_mode r i o (k.2.2.mono (hc.trans hf))).seq (n:=8) ?_
  intro b' hb e'
  have a : Lookup b' (fun x => format e i (p x)) := e'.congr fun x => exact_mode e i (p x)
  have d := (a.map kind).pair r (y.mono (hc.trans (hf.trans hb)))
  rw [Cable.kinds,Fintype.card_bool] at d
  exact d.map fun _ l j => ⟨a.mono l,j⟩
end MIPStar.GapFormal.HalfGap.Desk
end

/-! The geometry block with its private line parameter and masked character. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] (r : Root F)
    (e : Frame F) (i : Side)
local notation "D" => booth e

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
lemma correction (m : Mode) (t : Bool) (u : V F) (l : Dual F (Details F)) (z : Details F) :
    let g := l.comp (LinearMap.inl F (Geo F) (F × F))
    l z - (g (mask m t z.1) - (side (F:=F) i).get z.2 * g (onLine m u)) =
      l ((Feed.details i m t u).ker z) := by
  dsimp only
  rw [Feed.Partial.ker_app,map_sub,Feed.details_get]
  change l z - _ = l z - l ((LinearMap.inl F (Geo F) (F × F)) _)
  simp only [map_sub,map_smul,smul_eq_mul,LinearMap.comp_apply]

include r in
lemma restrict_last {l : X → Dual F (Details F)} {p : X → Previous F} (h : Knows a l)
    (k : (priorData e).Has a p) :
    Can a 1680 (fun b => Applied b l (fun x => (large D i).kern (p x))) := by
  refine Can.cost (m:=748+875) ?_ (by decide)
  refine (master r e i k).seq ?_
  rintro b t ⟨y,w⟩
  have u := ((prefix_full e).get k).snd.fst
  have z := masked r (t:=fun x => bit e (p x)) (h.fst.mono t) y w
  have s := shift r (h.fst.mono t) y (u.mono t)
  refine (z.pair s).map ?_
  rintro c g ⟨mk,sh⟩ v
  refine (((h v).mono (t.trans g)).sub
    ((mk v.1).sub (sh.scale ((side (F:=F) i).get v.2)))).congr ?_
  intro x
  exact correction i (format e i (p x)) (bit e (p x)) (p x).2.1 (l x) v

include r in
lemma third_fits : Fits (large D i) 4308 1680 := by
  let m := (priorData e).prod (character last)
  have h := (prefix_full e).get m.has.fst
  have k := know last m.has.snd
  exact enough (large D i) m h k (restrict_last r e i k m.has.fst) le_rfl

end MIPStar.GapFormal.HalfGap.Desk
end

/-! Decompose the board character across slots and prove all slices realizable. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    {d : Feed.Control F} {i : Side} {j : Fin 3}
    (P : Pairing F (Board F)) (s : Part F A B d i j)
variable {v : X → Board F}

/-- Fix all but one component to zero in the input of the character (sec:packing). -/
def slice (v : X → Board F) (k : J) : X → Dual F (Vault F) :=
  fun x => (P.form (v x)).comp (LinearMap.single F (fun _ : J => Vault F) k)

/-- Evaluate a pulled character using symmetry of the pairing (sec:packing). -/
lemma evaluate (L : Board F →ₗ[F] Board F) (l : Dual F (Board F)) (u : Board F) :
    l (P.pull L u) = P.form u (L (P.form.symm l)) := by
  have h := P.swap (P.form.symm l) (P.pull L u)
  simp only [Pairing.pull,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.dualMap_apply] at h
  exact h

/-- Sum the restricted characters to recover the original evaluation (sec:packing). -/
lemma rejoin (u : Board F) (x : X) :
    ∑ k, slice P v k x (u k) = P.form (v x) u := by
  simp only [slice,LinearMap.comp_apply,← map_sum]
  exact congrArg (P.form (v x)) (LinearMap.sum_single_apply (fun _ : J => Vault F) u)

def pack (u : Query F × Board F) (k : J) : A × Dual F B :=
  (s.q.get (u.1 k),(slice P (X:=Unit) (fun _ => u.2) k ()).comp s.v.put)

lemma surjective : Function.Surjective (pack P s) := by
  intro z
  let l : Dual F (Board F) :=
    ∑ k : J, (z k).2.comp (s.v.get.comp (LinearMap.proj k))
  refine ⟨(fun k => s.q.put (z k).1,P.form.symm l),funext fun k => Prod.ext (s.q.back _) ?_⟩
  apply LinearMap.ext
  intro u
  simp [pack,slice,l,Pi.single_apply,apply_ite (s.v.get),s.v.back]
  rw [sum_eq_single k]
  · simp
  · intro b _ ne; simp [ne]
  · simp

lemma view_pull {u : X → Query F × Board F} (t : X → Board F →ₗ[F] Board F)
    (h : ∀ k z, Seen a (fun x =>
      slice P (fun y => (u y).2) k x (t x z k))) :
    View a (fun x => P.pull (t x) (u x).2) := by
  intro l
  let z := P.form.symm l
  have g := Seen.sum (u:=fun k x => slice P (fun y => (u y).2) k x (t x z k))
    (fun k => h k z)
  exact g.congr fun x => (rejoin P (v:=fun y => (u y).2) (t x z) x).trans
    (evaluate P _ _ _).symm
end MIPStar.GapFormal.HalfGap.Desk
end

/-! Assemble the three character and prefix observations across all 16,934 slots. -/

noncomputable section

namespace MIPStar.GapFormal.HalfGap.Desk
open Finset Chip ScalePrice
open ScalePrice.First
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer)
open ScalePrice.First.Stage (Triple Packet Step Node)
open ScalePrice.Feed (Width Bits before pick mask onLine side)
open MIPStar.GapFormal.HalfGap.Feed (Vault Flags Details Prompt Info Ticket J Board Query)
open Cable (Kind kind booth)
open ScalePrice.Incidence (Pairing)
open Module (Dual)
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F X I : Type} [Field F] {a b : Bank F X}
variable {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    {d : Feed.Control F} {i : Side} {j : Fin 3}
    (P : Pairing F (Board F)) (s : Part F A B d i j)

def Readings (P : Pairing F (Board F)) (d : Feed.Control F) (i : Side) (j : Fin 3)
    (a : Bank F X) (u : X → Query F × Board F) :=
  View a (fun x => (Feed.plan d i).head j (u x).1) ∧
  View a (fun x => P.pull ((Feed.plan d i).piece j) (u x).2) ∧
  View a (fun x =>
    P.pull ((Feed.plan d i).cut j ((Feed.plan d i).head j (u x).1)) (u x).2)

lemma from_slots {u : X → Query F × Board F}
    (h : ∀ k, Present s a (fun x => pack P s (u x) k)) :
    Readings P d i j a u := by
  refine ⟨View.array fun k => ?_,view_pull P _ (u:=u) ?_,view_pull P _ (u:=u) ?_⟩
  · exact ((h k).1.linear s.q.put).congr fun x => (s.head _).symm
  · intro k z
    refine ((h k).2.1 (s.v.get (z k))).congr ?_
    intro x
    exact congrArg (slice P (fun y => (u y).2) k x) (s.piece (z k)).symm
  · intro k z
    refine ((h k).2.2 (s.v.get (z k))).congr ?_
    intro x
    exact congrArg (slice P (fun y => (u y).2) k x) (s.cut ((u x).1 k) (z k)).symm
variable {n p : ℕ}

lemma assemble (k : Fits s n p) :
    ∃ m : Parcel F (Query F × Board F) (n*16934) (p*16934) 0,
    ∀ {X : Type} {a : Bank F X} {z : X → Query F × Board F},
      m.Has a z → Readings P d i j a z := by
  obtain ⟨l,hl⟩ := k
  let r := Parcel.vec J l
  have w : Fintype.card J = 16934 := Fintype.card_fin _
  refine ⟨r.project (pack P s) (surjective P s) (by rw [w,mul_comm])
    (by rw [w,mul_comm]) (by simp),?_⟩
  intro T b z h
  have e : r.Has b (fun x => pack P s (z x)) := h
  apply from_slots P s
  intro k
  let f x := pack P s (z x) k
  have t := Parcel.vec_at l e k
  exact ⟨(hl.1.pull f).mono t,fun v => ((hl.2.1 v).pull f).mono t,
    fun v => ((hl.2.2 v).pull f).mono t⟩

end MIPStar.GapFormal.HalfGap.Desk
end
