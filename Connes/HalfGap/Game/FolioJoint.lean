import Connes.HalfGap.Base
import Connes.HalfGap.Game.Align
import Connes.HalfGap.Game.Chart
import Connes.HalfGap.Game.PanelBound
import Connes.HalfGap.Game.Splice
import Connes.HalfGap.Lemmas.FlagBounds

/-! costfree.tex. The joint and reference measurements and their question fields. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Bell
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open ScalePrice.Incidence (Pairing Plane)
open Incidence (Design Label)
open Square (Action same_sign)
open Matrix Finset
open scoped MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
variable {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [Fintype V] [DecidableEq V] (p : Pairing F V)
open ScalePrice.Bell
open Sampler (Plan scheme)
variable {Q : Type} [Fintype Q] [DecidableEq Q] (L : Plan F Q V)

/-- Coarse computational question and the character of its kernel (sec:freegame). -/
def jointRead := controlled p L.ask L.kern L.stable

/-- Preceding questions and the full character of a single block (sec:freegame). -/
def refRead (i : Fin 3) :=
  controlled p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s k => L.earlier s i k)

/-- Overlap with a seed measurement determines the joint question (sec:freegame). -/
lemma read_joint {a : Q × V} {b : V × V} {P : Projectors (V × V) (V × V)}
    (h : (jointRead p L).E a * P.E b ≠ 0)
    (e : ∀ k, ScalePrice.Bell.z p k * P.E b = sgn (p.twist.bit k b.1) • P.E b) :
    a.1 = L.ask b.1 :=
  overlap L.ask (M:=jointRead p L) (N:=P) (a:=a) (b:=b) h
    (ScalePrice.Bell.selected p L.ask L.kern L.stable a) (read_seed p L.ask (P.E b) b.1 e)

/-- The first joint question agrees with the opposite data seed (sec:freegame). -/
lemma dataA {a : Q × V} {b : V × V}
    (h : (jointRead p L).E a * (west p).measure.E b ≠ 0) :
    a.1 = L.ask b.1 :=
  read_joint p L (P:=(west p).measure) (a:=a) (b:=b) h (fun k => (west p).fst k b)

/-- The second joint question agrees with the opposite data seed (sec:freegame). -/
lemma dataB {a : V × V} {b : Q × V}
    (h : (top p).measure.E a * (jointRead p L).E b ≠ 0) :
    b.1 = L.ask a.1 :=
  read_joint p L (P:=(top p).measure) (a:=b) (b:=a)
    (reflected (M:=(top p).measure) (N:=jointRead p L) (a:=a) (b:=b) h)
    (fun k => (top p).fst k a)

/-- Each earlier question agrees with its reference prefix (sec:freegame). -/
lemma earlier {a b : Q × V} (i : Fin 3)
    (h : (jointRead p L).E a * (refRead p L i).E b ≠ 0) :
    L.head i a.1 = b.1 := by
  refine overlap (fun s => L.head i (L.ask s))
    (M:=jointRead p L) (N:=refRead p L i) (a:=a) (b:=b) h ?_
    (ScalePrice.Bell.selected p _ _ _ b)
  have w : band L.ask a.1 * (jointRead p L).E a = (jointRead p L).E a :=
    ScalePrice.Bell.selected p L.ask L.kern L.stable a
  conv_lhs => rhs; rw [← w]
  rw [← Matrix.mul_assoc,band_restrict,w]

omit [Fintype V] in
/-- The translation observable is Hermitian in characteristic two (sec:freegame). -/
lemma x_star (k : V) : (x p k)ᴴ = x p k :=
  weyl_star p _ _ ((pairing p).zero_left _)

/-- Overlapping joint and reference outcomes agree on the selected test (sec:freegame). -/
lemma picked {a b : Q × V} (i : Fin 3)
    (h : (jointRead p L).E a * (refRead p L i).E b ≠ 0) :
    (scheme L p).test i a = (scheme L p).ref i b := by
  have t := earlier p L (a:=a) (b:=b) i h
  refine Prod.ext t ?_
  change p.pull (L.piece i) a.2 = p.pull (L.cut i b.1) b.2
  apply p.injective
  funext k
  rw [p.pulled,p.pulled,p.symmetric a.2,p.symmetric b.2]
  have g := sign_x p L.ask L.kern L.stable a (L.piece i k)
  rw [L.localize,t] at g
  have r := sign_x p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s u => L.earlier s i u) b (L.cut i b.1 k)
  rw [L.subset] at r
  exact same_sign (P:=jointRead p L) (Q:=refRead p L i) (a:=a) (b:=b)
    h (x_star p _) g r

/-- Full block masks are projections, as for the three disjoint fields (sec:freegame). -/
def Blocks := ∀ i k, L.piece i (L.piece i k) = L.piece i k

/-- Overlapping full and reference readings agree on the corresponding block (sec:freegame). -/
lemma full (u : Blocks L) {a : V × V} {b : Q × V} (i : Fin 3) {M : Projectors (V × V) (V × V)}
    (h : M.E a * (refRead p L i).E b ≠ 0)
    (w : ∀ k, x p k * M.E a = sgn (p.twist.bit k a.2) • M.E a) :
    (scheme L p).block i a.2 = (scheme L p).block i b.2 := by
  change p.pull (L.piece i) a.2 = p.pull (L.piece i) b.2
  apply p.injective
  funext k
  rw [p.pulled,p.pulled,p.symmetric a.2,p.symmetric b.2]
  have r := sign_x p (fun s => L.head i (L.ask s)) (fun _ => L.piece i)
    (fun s u => L.earlier s i u) b (L.piece i k)
  rw [u i k] at r
  exact same_sign (P:=M) (Q:=refRead p L i) (a:=a) (b:=b)
    h (x_star p _) (w (L.piece i k)) r

end MIPStar.GapFormal.HalfGap.Bell
end

/-! Adaptive readout with prescribed zero coordinates. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- The section identity is only required on images. This includes all-zero readouts. -/
structure Partial (F A X : Type) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup X] [Module F X] where
  get : A →ₗ[F] X
  put : X →ₗ[F] A
  back : ∀ s, get (put (get s)) = get s
variable {F : Type} [Field F]
    {A B X Y : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]

namespace Partial
variable (a : Partial F A X)

def ker : A →ₗ[F] A := LinearMap.id - a.put.comp a.get

lemma ker_app (s : A) : a.ker s = s - a.put (a.get s) := rfl

lemma restore (s : A) : a.put (a.get s) + a.ker s = s := by rw [ker_app,add_sub_cancel]

lemma vanishes (s : A) : a.get (a.ker s) = 0 := by rw [ker_app,map_sub,back,sub_self]

lemma stable (s k : A) : a.get (s + a.ker k) = a.get s := by rw [map_add,vanishes,add_zero]

lemma proj (s : A) : a.ker (a.ker s) = a.ker s := by
  rw [ker_app,vanishes,map_zero,sub_zero]

def none : Partial F A X := ⟨0,0,by simp⟩

def full (x : Access F A X) : Partial F A X := ⟨x.get,x.put,fun _ => x.back _⟩

def pair (b : Partial F B Y) : Partial F (A × B) (X × Y) where
  get := a.get.prodMap b.get
  put := a.put.prodMap b.put
  back y := by simp only [LinearMap.prodMap_apply,back]

end Partial
end MIPStar.GapFormal.HalfGap.Feed
end

/-! Use the same seven-bit alphabet for questions in both roles. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
open Power Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
variable {X Y A : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype A]
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : X ≃ Y) {G : Game X Y A A}

def aliasGame (G : Game X Y A A) := freeGame fun x y => G.V x (e y)

def rename (S : QStrategy X X A A ι κ) : QStrategy X Y A A ι κ where
  ψ := S.ψ
  alice := S.alice
  bob := S.bob ∘ e.symm
  norm_ψ := S.norm_ψ

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
lemma rename_corr (S : QStrategy X X A A ι κ) (x y : X) (a b : A) :
    (rename e S).corr x (e y) a b = S.corr x y a b := by
  simp [QStrategy.corr,rename]

omit [Nonempty Y] [Fintype A] [Nonempty X] [Fintype Y] in
theorem alias_cmp (h : Comparison G) : Comparison (aliasGame e G) := by
  obtain ⟨K,_,s,t,c⟩ := h
  exact ⟨K,inferInstance,fun x y => s x (e y),fun x y => t x (e y),
    fun x y => c x (e y)⟩

omit [Nonempty Y] [Fintype A] [Nonempty X] [Fintype Y] in
theorem alias_mirrors (h : Mirrors G.V) : Mirrors (aliasGame e G).V := by
  obtain ⟨Z,D,_,S,l,k,f,g,h⟩ := h
  exact ⟨Z,D,inferInstance,S,l,k ∘ e,f,g ∘ e,fun x y => h x (e y)⟩

theorem alias_le (g : Free G) : (aliasGame e G).qValue ≤ G.qValue := by
  apply Game.qValue_le _ G.qValue_nonneg
  intro ι κ _ _ _ _ S
  refine le_trans ?_ (G.le_qValue (rename e S))
  change GapFormal.avg (aliasGame e G)
      (fun x y => ∑ a, ∑ b, if G.V x (e y) a b then S.corr x y a b else 0) ≤
    GapFormal.avg G (fun x y => ∑ a, ∑ b, if G.V x y a b then (rename e S).corr x y a b else 0)
  have k : Free (aliasGame e G) := uniform _
  rw [k.avg,g.avg]
  apply le_of_eq
  refine Draw.cong _ fun x => ?_
  rw [← ScalePrice.Wire.uniform_equiv e]
  simp only [rename_corr]

end MIPStar.GapFormal.HalfGap.Feed
end

/-! Merge the opposite pilot with the two shared color fields. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]
    {A B C D X Y Z T : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] [AddCommGroup D] [Module F D]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] [AddCommGroup T] [Module F T]
    (a : Partial F A X) (b : X → Partial F B Y) (c : X × Y → Partial F C Z)
    (d : X × Y → Z → Partial F D T)
local notation "S₁" => (A × B) × C × D
local notation "Q₁" => (X × Y) × Z × T

def firsts (i : Fin 3) (q : Q₁) : Q₁ :=
  match i with
  | 0 => ((q.1.1,0),0,0)
  | 1 => (q.1,0,0)
  | 2 => (q.1,q.2.1,0)

def chunkAt (i : Fin 3) : (S₁) →ₗ[F] (S₁) :=
  match i with
  | 0 => (a.ker.prodMap LinearMap.id).prodMap 0
  | 1 => LinearMap.prodMap 0 (LinearMap.id.prodMap 0)
  | 2 => LinearMap.prodMap 0 (LinearMap.prodMap 0 LinearMap.id)

def visit (s : S₁) : Q₁ :=
  let x := a.get s.1.1
  let y := (x,(b x).get s.1.2)
  let z := (c y).get s.2.1
  (y,z,(d y z).get s.2.2)

def base (q : Q₁) : S₁ :=
  ((a.put q.1.1,(b q.1.1).put q.1.2),(c q.1).put q.2.1,(d q.1 q.2.1).put q.2.2)

def kern (q : Q₁) : (S₁) →ₗ[F] (S₁) :=
  (a.ker.prodMap (b q.1.1).ker).prodMap
    ((c q.1).ker.prodMap (d q.1 q.2.1).ker)

lemma stable (s k : S₁) :
    visit a b c d (s + kern a b c d (visit a b c d s) k) = visit a b c d s := by
  simp only [visit,kern,LinearMap.prodMap_apply,Prod.fst_add,Prod.snd_add,Partial.stable]

lemma earlier (s k : S₁) (i : Fin 3) :
    firsts i (visit a b c d (s + chunkAt a i k)) = firsts i (visit a b c d s) := by
  fin_cases i <;> simp [firsts,visit,chunkAt,Partial.stable]

def adapt : Plan F (Q₁) (S₁) where
  ask := visit a b c d
  head := firsts
  piece := chunkAt a
  kern := kern a b c d
  cut i q := (kern a b c d q).comp (chunkAt a i)
  base := base a b c d
  split q s := by simp [chunkAt,kern,Partial.proj]
  project q s := by simp only [kern,LinearMap.prodMap_apply,Partial.proj]
  localize q i s := by fin_cases i <;> simp [kern,chunkAt,firsts]
  subset i q s := by fin_cases i <;> simp [kern,chunkAt,Partial.proj] <;> rfl
  stable s k := stable a b c d s k
  section_eq s := by
    simp only [base,visit,kern,LinearMap.prodMap_apply,Prod.mk_add_mk,Partial.restore]
  earlier s i k := earlier a b c d s k i

lemma blocks : Bell.Blocks (adapt a b c d) := by
  intro i k
  fin_cases i <;> simp [adapt,chunkAt,Partial.proj]
variable (p : Plan F X A)

def copies (J : Type) : Plan F (J → X) (J → A) where
  ask s j := p.ask (s j)
  head i q j := p.head i (q j)
  piece i := spread fun _ => p.piece i
  kern q := spread fun j => p.kern (q j)
  cut i q := spread fun j => p.cut i (q j)
  base q j := p.base (q j)
  split q s := funext fun j => p.split (q j) (s j)
  project q s := funext fun j => p.project (q j) (s j)
  localize q i s := funext fun j => p.localize (q j) i (s j)
  subset i o s := funext fun j => p.subset i (o j) (s j)
  stable s k := funext fun j => p.stable (s j) (k j)
  section_eq s := funext fun j => p.section_eq (s j)
  earlier s i k := funext fun j => p.earlier (s j) i (k j)

omit [AddCommGroup X] [Module F X] in
lemma many (h : Bell.Blocks p) (J : Type) : Bell.Blocks (copies p J) :=
  fun i k => funext fun j => h i (k j)

end MIPStar.GapFormal.HalfGap.Feed
end

/-! Pilot with two index bits, an active stage or a pass and seven bits. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

abbrev Ticket := (Fin 3 × Step) ⊕ Fin 53

abbrev Pilot := Bool × Bool × Ticket × Fin 128

abbrev Colors := (Fin 25 ⊕ Fin 39) × Fin 4096

structure Control (F : Type) where
  old : Slot.Control F
  pilot : F ≃ Pilot
  colors : F ≃ Colors

def stage : Ticket → Step
  | .inl (_,j) => j
  | .inr _ => 0

def live : Ticket → Bool
  | .inl _ => true
  | .inr _ => false
variable {F : Type} [Field F] (d : Control F) (i : Side)

def index (x : F) := (d.pilot x).1

def indexB (x : F) := (d.pilot x).2.1

def label (x : F) := (d.pilot x).2.2.1

def isLine (w : F) := (d.colors w).1.isLeft

inductive Tag
  | line | rare | pass
  deriving DecidableEq, Fintype

def tag (x : F × F) :=
  if live (label d x.1) then if isLine d x.2 then Tag.line else Tag.rare else Tag.pass

abbrev Info (F : Type) := V F × F × F

abbrev Prompt (F : Type) := (F × F) × Info F × Geo F

abbrev Flags (F : Type) := (V F × V F) × (F × F) × F × F

abbrev Details (F : Type) := Geo F × F × F

abbrev Vault (F : Type) := ((F × F) × F × F) × Flags F × Details F

def mode (x : F × F) (y : Info F) :=
  match tag d x with
  | .line => Mode.line
  | .rare => if Slot.bit d.old y.2.2 = i then .full else .prior (stage (label d x.1))
  | .pass => .skip

def first (i : Side) : Partial F (F × F) F := Partial.full (side i)

def select (x : F) : Partial F (F × F) F :=
  if live (label d x) then first (index d x) else .none

lemma selected (x : F) (u : F × F) :
    (select d x).get u = if live (label d x) then
        (if index d x then u.2 else u.1) else 0 := by
  unfold select first side
  split_ifs <;> rfl

end MIPStar.GapFormal.HalfGap.Feed
end

/-! Direction, role, type and geometry projections for one slot. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Feed
open Signal (Draw)
open ScalePrice.First ScalePrice.First.Arc ScalePrice.First.Stage
open ScalePrice.First.Slot (Mode Side Geo)
open ScalePrice.Wide (V Answer Lines through)
open ScalePrice.Feed (Access side chunk spread mask onLine Width)
open Sampler (Plan)
open Finset
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F] (d : Control F) (i : Side)

def lane (x : F × F) : Partial F (F × F) F :=
  match tag d x with
  | .line => first false
  | .rare => first true
  | .pass => .none

def orient (x : F × F) : Partial F (F × F) F :=
  if tag d x = .rare then first (indexB d x.1) else .none

def info (x : F × F) : Partial F (Flags F) (Info F) :=
  (Partial.full (side i)).pair ((lane d x).pair (orient d x))

def see (m : Mode) (b : Bool) (u : V F) : Geo F × F →ₗ[F] Geo F where
  toFun z := mask m b z.1-z.2 • onLine m u
  map_add' z w := by simp [add_smul,add_sub_add_comm]
  map_smul' a z := by simp [smul_sub,mul_smul]

def details (m : Mode) (b : Bool) (u : V F) : Partial F (Details F) (Geo F) where
  get := (see m b u).comp (LinearMap.id.prodMap (side (F:=F) i).get)
  put := LinearMap.inl _ _ _
  back x := by
    simp only [LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.id_apply,
      LinearMap.inl_apply,map_zero,see,LinearMap.coe_mk,AddHom.coe_mk,zero_smul,sub_zero,
      map_sub,map_smul,ScalePrice.Feed.twice,ScalePrice.Feed.on]

def lastBlock (x : F × F) (y : Info F) :=
  details i (mode d i x y) (Slot.bit d.old y.2.1) y.1

lemma info_get (x : F × F) (s : Flags F) :
    (info d i x).get s =
    ((side (F:=F) i).get s.1,(lane d x).get s.2.1,(orient d x).get s.2.2) := rfl

lemma details_get (m : Mode) (b : Bool) (u : V F) (s : Details F) :
    (details i m b u).get s = mask m b s.1-(side (F:=F) i).get s.2 • onLine m u := rfl

/-- The physical seed is made of four blocks grouped into three references. -/
def one : Plan F (Prompt F) (Vault F) := adapt (first i) (select d) (info d i) (lastBlock d i)

abbrev J := Fin 16934

abbrev Board (F : Type) := J → Vault F

abbrev Query (F : Type) := J → Prompt F

abbrev Reply (F : Type) := J → Answer F

abbrev Receipt (F : Type) := J → Triple F

/-- Apply each readout simultaneously in all slots. -/
def plan := copies (one d i) J

lemma pieces : Bell.Blocks (plan d i) := many _ (blocks _ _ _ _) _

abbrev priv (x : Vault F) := (side (F:=F) i).get x.1.1

def visible (x : Vault F) := (priv i x,(select d (priv i x)).get x.1.2)

def screen (x : Vault F) := (info d i (visible d i x)).get x.2.1

def format (x : Vault F) := mode d i (visible d i x) (screen d i x)

/-- Read the actual prompt. Unused coordinates are prescribed zeros. -/
def ask (x : Vault F) : Prompt F :=
  (visible d i x,screen d i x,(lastBlock d i (visible d i x) (screen d i x)).get x.2.2)

lemma ask_eq (x : Board F) (j : J) : (plan d i).ask x j = ask d i (x j) := rfl

def shared (x : Vault F) : Slot.Shared F := (x.2.1.2.1,x.2.2.1)

def dir (x : Vault F) := (side (F:=F) i).get x.2.1.1

def param (x : Vault F) := (side (F:=F) i).get x.2.2.2

def pilotWord (m : Mode) := Slot.castMode d.old (0,0,0,0,0) m

omit [Field F] in
lemma pilot_eq (m : Mode) : Slot.play d.old (pilotWord d m) = m :=
  Slot.play_cast _ _ _

def localSeed (x : Vault F) : Slot.Private F :=
  (pilotWord d (format d i x),(dir i x,0),param i x,0,0)

def seed (x : Vault F) : Slot.Seed F := (shared x,localSeed d false x,localSeed d true x)

lemma pick_seed (x : Vault F) :
    Slot.take i (seed d x) = localSeed d i x := by cases i <;> rfl

/-- Forget part of the metadata to execute the same visible comparison. -/
def forget (q : Prompt F) : Slot.Prompt F :=
  (pilotWord d (mode d i q.1 q.2.1),(q.2.1.1,q.2.1.2.1),q.2.2,0)

lemma playing (x : Vault F) :
    Slot.play d.old (localSeed d i x).1 = format d i x := pilot_eq ..

lemma flag_eq (x : Vault F) :
    Slot.flag d.old (shared x) (localSeed d i x) = (screen d i x).2.1 := by
  rw [Slot.flag,playing,format,mode,screen,info_get,lane]
  cases tag d (visible d i x) <;> simp only
  · rfl
  · split_ifs <;> rfl
  · rfl

lemma detail_eq (x : Vault F) :
    Slot.cover d.old (shared x) (localSeed d i x) = (ask d i x).2.2 := by
  rw [← ScalePrice.Feed.expose_eq,playing,flag_eq]
  change _ = (lastBlock d i (visible d i x) (screen d i x)).get x.2.2
  rw [lastBlock,details_get]
  simp only [ScalePrice.Feed.expose,LinearMap.coe_mk,AddHom.coe_mk,localSeed,map_zero,
    sub_zero,add_zero]
  rfl

lemma prompt_eq (x : Vault F) :
    forget d i (ask d i x) = Slot.ask d.old i (seed d x) := by
  rw [Slot.ask,pick_seed,Slot.showTo]
  change _ = (_,(_,Slot.flag d.old (shared x) _),Slot.cover d.old (shared x) _,_)
  rw [flag_eq,detail_eq]
  rfl

end MIPStar.GapFormal.HalfGap.Feed
end
