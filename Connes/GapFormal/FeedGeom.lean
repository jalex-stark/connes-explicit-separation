import Connes.GapFormal.Stage2Game

/-! costfree.tex. One block with a pivot section (sec:freegame). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Feed
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin
open Signal (Draw)
open First First.Arc First.Stage First.Slot
open Wide (V Answer Lines through)
open Incidence (Pairing Design)
open Sampler (Plan)

section
open Matrix Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

section

/-- For fixed preceding outputs every block is linear with a right inverse. -/
structure Access (F A X : Type) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup X] [Module F X] where
  get : A →ₗ[F] X
  put : X →ₗ[F] A
  back : ∀ x, get (put x) = x

variable {F : Type} [Field F]
    {A B C X Y Z : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]

namespace Access

variable (a : Access F A X)

/-- Project onto the kernel of the readout using its chosen section. -/
def ker : A →ₗ[F] A := LinearMap.id - a.put.comp a.get

/-- Evaluate the complementary projection by subtracting the restored readout. -/
lemma ker_app (s : A) : a.ker s = s - a.put (a.get s) := rfl

/-- The restored readout and the kernel projection sum to the seed. -/
lemma restore (s : A) : a.put (a.get s) + a.ker s = s := by
  rw [ker_app,add_sub_cancel]

/-- The kernel projection has zero readout. -/
lemma vanishes (s : A) : a.get (a.ker s) = 0 := by
  rw [ker_app,map_sub,back,sub_self]

/-- Moving along the kernel preserves the readout. -/
lemma stable (s k : A) : a.get (s + a.ker k) = a.get s := by
  rw [map_add,vanishes,add_zero]

/-- The complementary projection is idempotent. -/
lemma proj (s : A) : a.ker (a.ker s) = a.ker s := by
  rw [ker_app,vanishes,map_zero,sub_zero]

/-- Read through a section of a larger block. -/
def down (b : Access F X Y) : Access F A Y where
  get := b.get.comp a.get
  put := a.put.comp b.put
  back y := by simp only [LinearMap.comp_apply,back]

/-- Combine two readouts and sections on a product. -/
def pair (b : Access F B Y) : Access F (A × B) (X × Y) where
  get := a.get.prodMap b.get
  put := a.put.prodMap b.put
  back y := by simp only [LinearMap.prodMap_apply,back]

end Access

end

/-! Adaptive dependence on the preceding outputs (sec:freegame). -/
section
variable {F : Type} [Field F]
    {A B C X Y Z : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z]
variable (a : Access F A X) (b : X → Access F B Y) (c : X → Y → Access F C Z)
local notation "S₁" => A × B × C
local notation "Q₁" => X × Y × Z

/-- Keep only the outputs preceding the specified block. -/
def firsts (i : Fin 3) (q : Q₁) : Q₁ :=
  match i with
  | 0 => 0
  | 1 => (q.1,0,0)
  | 2 => (q.1,q.2.1,0)

/-- Projection onto a single block of the three-block seed. -/
def chunk (F A B C : Type) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C] (i : Fin 3) :
    (A × B × C) →ₗ[F] (A × B × C) :=
  match i with
  | 0 => LinearMap.id.prodMap 0
  | 1 => LinearMap.prodMap 0 (LinearMap.id.prodMap 0)
  | 2 => LinearMap.prodMap 0 (LinearMap.prodMap 0 LinearMap.id)

/-- Read the three outputs in order adapting to the preceding values. -/
def visit (s : S₁) : Q₁ :=
  let x := a.get s.1
  let y := (b x).get s.2.1
  (x,y,(c x y).get s.2.2)

/-- Choose a preimage using the three successive sections. -/
def back (q : Q₁) : S₁ := (a.put q.1,(b q.1).put q.2.1,(c q.1 q.2.1).put q.2.2)

/-- Product of the three kernel projections at a given output. -/
def kernel (q : Q₁) : (S₁) →ₗ[F] (S₁) :=
  a.ker.prodMap ((b q.1).ker.prodMap (c q.1 q.2.1).ker)

/-- The adaptive prediction is constant along its selected kernel. -/
lemma stable (s k : S₁) :
    visit a b c (s + kernel a b c (visit a b c s) k) = visit a b c s := by
  simp only [visit,kernel,LinearMap.prodMap_apply,Prod.fst_add,Prod.snd_add,Access.stable]

/-- Truncation of the observed word retains exactly the preceding blocks. -/
lemma earlier (s k : S₁) (i : Fin 3) :
    firsts i (visit a b c (s + chunk F A B C i k)) = firsts i (visit a b c s) := by
  fin_cases i <;>
    simp [firsts,visit,chunk]

/-! sec:packed. The adaptive block sampler with a padded head. -/

/-- Three successive linear blocks with all previous outputs available. -/
def triple : Plan F (Q₁) (S₁) where
  ask := visit a b c
  head := firsts
  piece := chunk F A B C
  kern := kernel a b c
  cut i q := (kernel a b c q).comp (chunk F A B C i)
  base := back a b c
  split s := by simp [chunk]
  project q s := by simp only [kernel,LinearMap.prodMap_apply,Access.proj]
  localize q i s := by
    fin_cases i <;> simp [kernel,chunk,firsts]
  subset i q s := by
    fin_cases i <;> simp [kernel,chunk]
    rfl
  stable s k := stable a b c s k
  section_eq s := by
    simp only [back,visit,kernel,LinearMap.prodMap_apply,Prod.mk_add_mk,Access.restore]
  earlier s i k := earlier a b c s k i

/-- The adaptive sampler meets the three-block requirements with padded prefixes. -/
lemma blocks : Bell.Blocks (triple a b c) := by
  intro i k
  fin_cases i <;> simp [triple,chunk]

end

/-! Independent copies with the same block order (sec:freegame). -/
section
variable {F A X J : Type} [Field F] [AddCommGroup A] [Module F A] (p : Plan F X A)

/-- Apply a family of linear maps coordinatewise. -/
def spread (l : J → A →ₗ[F] A) : (J → A) →ₗ[F] (J → A) where
  toFun s j := l j (s j)
  map_add' s t := funext fun j => map_add (l j) (s j) (t j)
  map_smul' c s := funext fun j => map_smul (l j) c (s j)

/-- Each block uses the corresponding block of every copy. -/
def copies (J : Type) : Plan F (J → X) (J → A) where
  ask s j := p.ask (s j)
  head i q j := p.head i (q j)
  piece i := spread fun _ => p.piece i
  kern q := spread fun j => p.kern (q j)
  cut i q := spread fun j => p.cut i (q j)
  base q j := p.base (q j)
  split s := funext fun j => p.split (s j)
  project q s := funext fun j => p.project (q j) (s j)
  localize q i s := funext fun j => p.localize (q j) i (s j)
  subset i o s := funext fun j => p.subset i (o j) (s j)
  stable s k := funext fun j => p.stable (s j) (k j)
  section_eq s := funext fun j => p.section_eq (s j)
  earlier s i k := funext fun j => p.earlier (s j) i (k j)

/-- Independent copies of a sampler preserve the three-block structure. -/
lemma many (h : Bell.Blocks p) (J : Type) : Bell.Blocks (copies p J) :=
  fun i k => funext fun j => h i (k j)

end

/-! costfirst.tex. Reordering the slot, with 175 unused fields (sec:intermediate). -/
variable {F : Type} [Field F] (d : Control F) (i : Side)

/-- One value of a given type for each player. -/
abbrev Sides (A : Type) := A × A
/-- A direction and one field entry. -/
abbrev Info (F : Type) := V F × F
/-- Two common flags and both local direction records. -/
abbrev Flags (F : Type) := Sides F × Sides (Info F)
/-- Filler parameter, geometry and private padding. -/
abbrev Fill (F : Type) := F × Geo F × Pad F
/-- Extra field coordinates unused by the sampler. -/
abbrev ExtraPad (F : Type) := Fin 175 → F
/-- Shared geometry and both private filler blocks with the extra coordinates. -/
abbrev Details (F : Type) := Geo F × Sides (Fill F) × ExtraPad F
/-- Seed of a single slot laid out in the three sampling blocks. -/
abbrev Vault (F : Type) := Sides F × Flags F × Details F

/-- Flattening agrees with the seed used by the single-slot game. -/
def reorder (F : Type) : Vault F ≃ Seed F × ExtraPad F where
  toFun v := (((v.2.1.1,v.2.2.1),(v.1.1,v.2.1.2.1,v.2.2.2.1.1),
    (v.1.2,v.2.1.2.2,v.2.2.2.1.2)),v.2.2.2.2)
  invFun v := ((v.1.2.1.1,v.1.2.2.1),(v.1.1.1,v.1.2.1.2.1,v.1.2.2.2.1),
    v.1.1.2,(v.1.2.1.2.2,v.1.2.2.2.2),v.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Recover the protocol seed from the rearranged padded seed. -/
def seed (v : Vault F) := (reorder F v).1

/-- Project to one player with zero on the other side as section. -/
def side {A : Type} [AddCommGroup A] [Module F A] (i : Side) : Access F (Sides A) A :=
  if i then
    ⟨LinearMap.snd F A A,LinearMap.inr F A A,fun _ => rfl⟩
  else
    ⟨LinearMap.fst F A A,LinearMap.inl F A A,fun _ => rfl⟩

/-- Read the first pilot block of the selected player. -/
def pilot (i : Side) : Access F (Sides F) F := side i

/-- Select a common flag or a private filler according to the mode. -/
def byMode (m : Mode) (s : Sides F) (a : F) : F :=
  match m with
  | .line => s.1
  | .full | .prior _ => s.2
  | .skip => a

/-- Choose the field entries giving the prescribed flag in each mode. -/
def sectionFlag (m : Mode) (b : F) : Sides F × F :=
  match m with
  | .line => ((b,0),0)
  | .full | .prior _ => ((0,b),0)
  | .skip => ((0,0),b)

/-! The adaptive flag and direction block (sec:intermediate). -/
section
variable (m : Mode)

/-- Read the direction and the active flag linearly for the selected mode. -/
def seeFlag : Flags F →ₗ[F] Info F where
  toFun s := let x := (side (F:=F) i).get s.2
             (x.1,byMode m s.1 x.2)
  map_add' x y := by cases m <;> simp [byMode]; rfl
  map_smul' t x := by cases m <;> simp [byMode]; rfl

/-- Insert the direction and flag into the entries read by that mode. -/
def putFlag : Info F →ₗ[F] Flags F where
  toFun x := let y := sectionFlag m x.2
             (y.1,(side (F:=F) i).put (x.1,y.2))
  map_add' x y := by
    cases i <;> cases m <;> simp [side,sectionFlag] <;> rfl
  map_smul' t x := by
    cases i <;> cases m <;> simp [side,sectionFlag] <;> rfl

/-- A private pivot is used for the flag only on skip. -/
def middle : Access F (Flags F) (Info F) where
  get := seeFlag i m
  put := putFlag i m
  back x := by
    simp only [seeFlag,putFlag,LinearMap.coe_mk,AddHom.coe_mk,Access.back]
    cases m <;> rfl

/-- Choose the second block readout from the pilot. -/
def second (x : F) := middle (F:=F) i (play d x)

end

/-! Diagonal pivot masks on the geometry fields (sec:intermediate). -/
variable (m : Mode) (t : Bool) (u : V F)

/-- Zero the challenge coordinates at and after a given stage. -/
def before (j : Step) : V F →ₗ[F] V F where
  toFun z i := if i < j then z i else 0
  map_add' x y := by funext k; by_cases h : k < j <;> simp [h]
  map_smul' l x := by funext k; by_cases h : k < j <;> simp [h]

/-- Keep the indicated address and zero the other one. -/
def pick (t : Bool) : First.Pair F →ₗ[F] First.Pair F :=
  if t then LinearMap.prodMap 0 LinearMap.id else LinearMap.prodMap LinearMap.id 0

/-- Select the geometry fields visible at the current mode and flag. -/
def mask : Geo F →ₗ[F] Geo F :=
  match m with
  | .line => (pick t).prodMap (LinearMap.prodMap 0 (LinearMap.id.prodMap 0))
  | .full => LinearMap.id
  | .prior j => LinearMap.id.prodMap (LinearMap.id.prodMap ((before j).prodMap 0))
  | .skip => 0

/-- The prefix projection is idempotent. -/
lemma before_twice (j : Step) (z : V F) : before j (before j z) = before j z := by
  funext k
  by_cases h : k < j <;> simp [before,h]

/-- The full visibility mask is idempotent. -/
lemma twice (x : Geo F) : mask m t (mask m t x) = mask m t x := by
  cases m <;> cases t <;> simp [mask,pick,before_twice]

/-- Place a direction in the origin field only for a line mode. -/
def onLine : V F →ₗ[F] Geo F :=
  if m = .line then
    (0 : V F →ₗ[F] First.Pair F).prod ((0 : V F →ₗ[F] First.Weight F).prod
      ((LinearMap.id : V F →ₗ[F] V F).prod 0))
  else 0

/-- The visibility mask fixes the inserted direction field. -/
lemma on (z : V F) : mask m t (onLine m z) = onLine m z := by
  cases m <;> cases t <;> simp [mask,pick,onLine]

end

/-! A shift along the given direction on line mode (sec:intermediate). -/
open Finset
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

variable {F : Type} [Field F] (d : Control F) (i : Side)
variable (m : Mode) (t : Bool) (u : V F)

/-- Combine public and filler fields with the shift along the chosen direction. -/
def expose : (Geo F × Fill F) →ₗ[F] Geo F × Pad F where
  toFun x := (mask m t x.1 + (x.2.2.1 - mask m t x.2.2.1) - x.2.1 • onLine m u,x.2.2.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add,add_smul]
    congr 1
    abel
  map_smul' a x := by
    simp [smul_add,smul_sub,mul_smul]

/-- Choose a preimage of the required geometry and padding. -/
def locate : (Geo F × Pad F) →ₗ[F] Geo F × Fill F where
  toFun x := (mask m t x.1,0,x.1 - mask m t x.1,x.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,map_add,add_zero]
    simp only [add_sub_add_comm]
  map_smul' a x := by
    simp [smul_sub]

/-- Package geometry exposure and its section as an adaptive access. -/
def geometry : Access F (Geo F × Fill F) (Geo F × Pad F) where
  get := expose m t u
  put := locate m t
  back x := by
    simp only [expose,locate,LinearMap.coe_mk,AddHom.coe_mk,map_sub,twice,zero_smul,
      sub_self,sub_zero,add_sub_cancel]

end MIPStar.GapFormal.ScalePrice.Feed
