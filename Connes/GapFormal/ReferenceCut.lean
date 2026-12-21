import Connes.GapFormal.WiringData

/-! costcircuit.tex. Track a dual vector by its evaluation at every fixed input (sec:packing). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Reference
open Finset Circuit First Feed
open First.Slot (Control Mode Side Prompt Geo Private Shared Pad)
open Wide (V Answer)
open First.Stage (Triple Packet Step Node)
open scoped Classical
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

variable {F X I : Type} [Field F] {a b : Bank F X}
open Module (Dual)
open Wiring (Kind kind)

section
variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}

section

/-- Access to every fixed evaluation of a varying functional. -/
def Knows (a : Bank F X) (l : X → Dual F A) :=
  ∀ v, Seen a (fun x => l x v)

namespace Knows

/-- Enlarging a bank preserves evaluation on fixed vectors. -/
lemma mono (h : Knows a l) (p : a ≤ b) : Knows b l := fun v => (h v).mono p

/-- Pointwise equality transfers all known evaluations. -/
lemma congr (h : Knows a l) (p : ∀ x v, l x v = k x v) : Knows a k :=
  fun v => (h v).congr (fun x => p x v)

/-- Precomposition with a fixed linear map preserves known evaluations. -/
lemma comp (h : Knows a l) (t : B →ₗ[F] A) : Knows a (fun x => (l x).comp t) :=
  fun v => h (t v)

/-- Add the evaluations of two functionals. -/
lemma add (h : Knows a l) (g : Knows a k) : Knows a (fun x => l x + k x) :=
  fun v => (h v).add (g v)

/-- Subtract the evaluations of two functionals. -/
lemma sub (h : Knows a l) (g : Knows a k) : Knows a (fun x => l x - k x) :=
  fun v => (h v).sub (g v)

variable {d : X → Dual F (A × B)}

/-- Read the restriction to the left summand. -/
lemma fst (h : Knows a d) : Knows a (fun x => (d x).comp (LinearMap.inl F A B)) :=
  h.comp _

/-- Read the restriction to the right summand. -/
lemma snd (h : Knows a d) : Knows a (fun x => (d x).comp (LinearMap.inr F A B)) :=
  h.comp _

/-- Combine the two restrictions to evaluate on every pair. -/
lemma pair (h : Knows a (fun x => (d x).comp (LinearMap.inl F A B)))
    (g : Knows a (fun x => (d x).comp (LinearMap.inr F A B))) : Knows a d := by
  rintro ⟨u,v⟩
  refine ((h u).add (g v)).congr fun x => ?_
  simp only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,← map_add,
    Prod.mk_add_mk,add_zero,zero_add]

end Knows

end

/-! Coordinate counts also work in the dual basis (sec:packing). -/
variable [Fintype F] [CharP F 2] (r : Root F)

section

omit [CharP F 2] [Fintype F] in
/-- Expand a functional in the coordinates of a linear equivalence. -/
lemma expansion [Fintype I] [DecidableEq I] (d : A ≃ₗ[F] (I → F)) (z : A) (f : Dual F A) :
    f z = ∑ i, d z i * f (d.symm (Pi.single i 1)) := by
  conv_lhs => rw [← d.symm_apply_apply z,pi_eq_sum_univ' (d z)]
  simp only [map_sum,map_smul,smul_eq_mul]

omit [CharP F 2] [Fintype F] in
/-- Values on the coordinate basis determine all fixed evaluations. -/
lemma basis [Fintype I] [DecidableEq I] (d : A ≃ₗ[F] (I → F))
    (h : ∀ i, Seen a (fun x => l x (d.symm (Pi.single i 1)))) : Knows a l := by
  intro z
  exact (Seen.sum (u:=fun i x => d z i * l x (d.symm (Pi.single i 1)))
    (fun i => (h i).scale _)).congr fun _ => (expansion ..).symm

include r in
/-- Compute the functional switched by a selector using one product per coordinate. -/
lemma switch [Fintype A] {n : ℕ} (w : Width F A n)
    (h : Knows a l) {j : X → I} (v : Lookup a j) (p : I → Prop) :
    Can a (n*4) (fun b => Knows b (fun x => if p (j x) then l x else 0)) := by
  let d := coords w
  let e (i : Fin n) := d.symm (Pi.single i 1)
  let f i x := if p (j x) then l x (e i) else 0
  have g := Can.each (R:=fun i b => Seen b (f i))
    fun i => Wiring.scalar r v p (h (e i)) (Seen.const 0)
  rw [Fintype.card_fin] at g
  refine g.map fun b _ t => basis d fun i => (t i).congr fun x => ?_
  by_cases k : p (j x) <;> simp [k,f,e]

end

/-! Controlled blocks in the transpose of the character map (sec:packing). -/

/-- The bank evaluates the functional after a variable linear map. -/
def Applied (a : Bank F X) (l : X → Dual F A) (p : X → A →ₗ[F] A) :=
  Knows a (fun x => (l x).comp (p x))

namespace Applied

omit [CharP F 2] [Fintype F] in
/-- Combine the actions on the two blocks of a product. -/
lemma prod {f : X → Dual F (A × B)} {p : X → A →ₗ[F] A} {q : X → B →ₗ[F] B}
    (h : Applied a (fun x => (f x).comp (LinearMap.inl F A B)) p)
    (k : Applied a (fun x => (f x).comp (LinearMap.inr F A B)) q) :
    Applied a f (fun x => (p x).prodMap (q x)) := by
  rintro ⟨z,w⟩
  refine ((h z).add (k w)).congr fun x => ?_
  simp only [LinearMap.comp_apply,LinearMap.prodMap_apply,LinearMap.inl_apply,
    LinearMap.inr_apply,← map_add,Prod.mk_add_mk,add_zero,zero_add]

end Applied

/-- Keep or zero a whole block according to the control. -/
def enable (F A : Type) [Field F] [AddCommGroup A] [Module F A] (p : Prop) : A →ₗ[F] A :=
  if p then LinearMap.id else 0

include r in
/-- Apply a controlled identity using one product per coordinate. -/
lemma enabled [Fintype A] {n : ℕ} (w : Width F A n) (h : Knows a l)
    {j : X → I} (v : Lookup a j) (p : I → Prop) :
    Can a (n*4) (fun b => Applied b l (fun x => enable F A (p (j x)))) := by
  refine (switch r w h v p).map fun _ _ t => Knows.congr t ?_
  intro x z
  by_cases u : p (j x) <;> simp [enable,u]

end

/-! Diagonal map for the prefix of the point (sec:packing). -/
section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

section

/-- Linear mask on the coordinates shown in each mode. -/
def visible (m : Mode) : V F →ₗ[F] V F :=
  match m with
  | .line | .full => LinearMap.id
  | .prior j => before j
  | .skip => 0

omit [Fintype F] [CharP F 2] in
/-- Keep a coordinate in a visible position and set it to zero in a hidden position. -/
lemma single (m : Mode) (i : Step) (x : F) :
    visible m (Pi.single i x) =
    if Wiring.shown i m then Pi.single i x else 0 := by
  cases m with
  | prior j =>
    funext k
    by_cases h : k = i
    · subst k
      by_cases e : i < j <;> simp [visible,before,Wiring.shown,e]
    by_cases e : i < j <;> simp [visible,before,Wiring.shown,Pi.single_eq_of_ne h,e]
  | _ => simp [visible,Wiring.shown]

include r in
/-- Restrict a character to the visible point coordinates. -/
lemma restrict {l : X → Dual F (V F)} (h : Knows a l) (v : Lookup a m) :
    Can a (153*4) (fun b => Applied b l (fun x => visible (m x))) := by
  let f (i : Step) (x : X) :=
    if Wiring.shown i (m x) then l x (Pi.single i 1) else 0
  have u := Can.each (R:=fun i b => Seen b (f i))
    fun i => Wiring.scalar r v (Wiring.shown i) (h (Pi.single i 1)) (Seen.const 0)
  refine u.map fun b _ q => basis (LinearEquiv.refl F (V F)) fun i =>
    (q i).congr fun x => ?_
  simp only [f,LinearMap.comp_apply,LinearEquiv.refl_symm,LinearEquiv.refl_apply,single]
  split <;> simp

end

/-! All 721 coordinates of the geometry on a character (sec:packing). -/
section

/-- Address blocks enabled by the mode and tag. -/
def addresses (m : Mode) (t : Bool) : First.Pair F →ₗ[F] First.Pair F :=
  (enable F (Addr F) (Wiring.address false (kind m,t))).prodMap
    (enable F (Addr F) (Wiring.address true (kind m,t)))

/-- Block diagonal form of the geometry mask. -/
def diagonal (m : Mode) (t : Bool) : Geo F →ₗ[F] Geo F :=
  (addresses m t).prodMap ((enable F (First.Weight F) (Wiring.sharedWeight m)).prodMap
    ((visible m).prodMap (enable F (Stage.Report F) (m = .full))))

omit [CharP F 2] [Fintype F] in
/-- The diagonal construction agrees with the geometry mask. -/
lemma diag_eq (m : Mode) (t : Bool) : diagonal (F:=F) m t = mask m t := by
  cases m <;> cases t <;>
    simp [diagonal,addresses,enable,Wiring.sharedWeight,Wiring.address,kind,visible,mask,pick]

include r in
/-- Apply the mask using one product per geometry coordinate. -/
lemma masked {l : X → Dual F (Geo F)} (h : Knows a l)
    (v : Lookup a (fun x => (m x,t x))) :
    Can a (721*4) (fun b => Applied b l (fun x => mask (m x) (t x))) := by
  have f := v.map (fun z => (kind z.1,z.2))
  have y := v.map Prod.fst
  have h₁ := enabled r Width.addr h.fst.fst f (Wiring.address false)
  have h₂ := enabled r Width.addr h.fst.snd f (Wiring.address true)
  have h₃ := enabled r Width.weight h.snd.fst y Wiring.sharedWeight
  have h₄ := restrict r h.snd.snd.fst y
  have h₅ := enabled r (Width.arr 69) h.snd.snd.snd y (· = .full)
  refine ((h₁.pair h₂).pair (h₃.pair (h₄.pair h₅))).map ?_
  rintro b _ ⟨⟨v,w⟩,s,j,k⟩
  simp only [← diag_eq]
  exact Applied.prod (Applied.prod v w) (Applied.prod s (Applied.prod j k))

end

/-! One extra column from the private shift (sec:packing). -/

/-- Include a line shift in the geometry space. -/
def line : V F →ₗ[F] Geo F := onLine .line

omit [CharP F 2] [Fintype F] in
/-- The private shift is zero outside line mode. -/
lemma on_line (m : Mode) (u : V F) :
    onLine m u = if m = .line then line u else 0 := by
  cases m <;> simp [line,onLine]

include r in
/-- Evaluate the variable dot product using 153 products. -/
lemma dot {l : X → Dual F (V F)} (h : Knows a l) (g : View a u) :
    Can a (153*4) (fun b => Seen b (fun x => l x (u x))) := by
  have k := Seen.products r (u:=fun i x => u x i) (v:=fun i x => l x (Pi.single i 1))
    (fun i => (g.atIndex i).seen) (fun i => h _)
  refine k.map fun _ _ j =>
    (Seen.sum (u:=fun i x => u x i * l x (Pi.single i 1)) j).congr fun x => ?_
  exact (expansion (LinearEquiv.refl F (V F)) (u x) (l x)).symm

include r in
/-- Gate the private shift evaluation with one extra product. -/
lemma shift {l : X → Dual F (Geo F)} (h : Knows a l) (k : Lookup a m) (g : View a u) :
    Can a (154*4) (fun b => Seen b (fun x => l x (onLine (m x) (u x)))) := by
  refine (dot r (h.comp line) g).seq (n:=4) fun b hb d => ?_
  refine (Wiring.scalar r (k.mono hb) (· = .line) d (Seen.const 0)).map ?_
  intro _ _ f
  exact f.congr fun x => by by_cases t : m x = .line <;> simp [t,on_line]

end

/-! Whole pivot fields and the only off-diagonal term (sec:packing). -/

/-- Geometry and padding in the local reference block. -/
abbrev Local (F : Type) := Geo F × Fill F

/-- Compute the pivot projection in the four fields of the block. -/
lemma pivots (m : Mode) (t : Bool) (u : V F) (z : Local F) :
    (geometry m t u).put ((geometry m t u).get z) =
    (mask m t z.1 - z.2.1 • onLine m u,0,z.2.2.1 - mask m t z.2.2.1,z.2.2.2) := by
  simp only [geometry,expose,locate,LinearMap.coe_mk,AddHom.coe_mk,map_sub,map_add,
    map_smul,twice,on,sub_self,add_zero]
  congr 2
  abel

/-- Restriction of the character to the main geometry. -/
def main (l : Dual F (Local F)) := l.comp (LinearMap.inl F (Geo F) (Fill F))

/-- Restriction to the geometry stored in the filler. -/
def filler (l : Dual F (Local F)) :=
  ((l.comp (LinearMap.inr F (Geo F) (Fill F))).comp
    (LinearMap.inr F F (Geo F × Pad F))).comp (LinearMap.inl F (Geo F) (Pad F))

/-- Separate the two masks, the private shift and the padding in the kernel evaluation. -/
lemma split (m : Mode) (t : Bool) (u : V F) (l : Dual F (Local F)) (z : Local F) :
    l ((geometry m t u).ker z) =
      l z - (main l (mask m t z.1) - z.2.1 * main l (onLine m u) +
        (filler l z.2.2.1 - filler l (mask m t z.2.2.1)) + l (0,0,0,z.2.2.2)) := by
  simp only [Access.ker_app,pivots,main,filler,LinearMap.comp_apply,
    LinearMap.inl_apply,LinearMap.inr_apply,← smul_eq_mul,← map_smul,← map_add,← map_sub]
  simp only [Prod.mk_sub_mk,Prod.smul_mk,Prod.mk_add_mk,sub_zero,
    zero_add,add_zero,smul_zero]
  rw [map_smul]

/-! The active geometry block on a character. -/
section
variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

include r in
/-- Apply the geometry kernel to a character within the stated product budget (sec:packing). -/
lemma geometry_seen {l : X → Dual F (Local F)} (h : Knows a l)
    (v : Lookup a (fun x => (m x,t x))) (g : View a u) :
    Can a (1596*4) (fun b =>
      Applied b l (fun x => (geometry (m x) (t x) (u x)).ker)) := by
  have left : Knows a (fun x => main (l x)) := h.fst
  have right : Knows a (fun x => filler (l x)) := h.snd.snd.fst
  have k := ((masked r left v).pair (masked r right v)).pair (shift r left (v.map Prod.fst) g)
  refine k.map ?_
  rintro b p ⟨⟨l₁,l₂⟩,s⟩ z
  have w := ((l₁ z.1).sub (s.scale z.2.1)).add (((right z.2.2.1).mono p).sub (l₂ z.2.2.1))
  have y := w.add ((h (0,0,0,z.2.2.2)).mono p)
  exact (((h z).mono p).sub y).congr fun x => (split ..).symm

end

/-! Embed the active fields into the padded geometry block (sec:packing). -/
section
variable {A B C : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [AddCommGroup C] [Module F C] {l k : X → Dual F A}

section

/-- The focused kernel replaces the selected block and preserves the rest. -/
lemma down (f : Access F A B) (g : Access F B C) (w : A) :
    (f.down g).ker w = w - f.put (f.get w) + f.put (g.ker (f.get w)) := by
  simp only [Access.ker_app,Access.down,LinearMap.comp_apply,map_sub]
  abel

/-- Lift a known action on the selected block to the ambient character. -/
lemma focused (f : Access F A B) {g : X → Access F B C}
    (h : Knows a l) (k : Applied a (fun x => (l x).comp f.put) (fun x => (g x).ker)) :
    Applied a l (fun x => (f.down (g x)).ker) := by
  intro v
  refine ((h (v - f.put (f.get v))).add (k (f.get v))).congr fun x => ?_
  simp only [LinearMap.comp_apply,down,map_add]

variable [Fintype F] [CharP F 2] (r : Root F)
variable {m : X → Mode} {t : X → Bool} {u : X → V F}

variable {q : X → Prompt F} (d : Control F) (i : Side)

include r in
/-- Apply the geometry kernel in the third padded block. -/
lemma third_seen {l : X → Dual F (Details F)} (h : Knows a l)
    (v : Lookup a (fun x => (Slot.mode d (q x),Slot.tag d (q x))))
    (g : View a (fun x => Slot.dir (q x))) :
    Can a (1596*4) (fun b => Applied b l (fun x =>
      (third d i (q x).1 (q x).2.1).ker)) := by
  let p := focus (F:=F) i
  have t := geometry_seen r (h.comp p.put) v g
  exact t.map fun _ k j => focused (focus i)
    (g:=fun x => geometry (Slot.mode d (q x)) (Slot.tag d (q x)) (Slot.dir (q x)))
    (h.mono k) j

end

/-! A deliberate overestimate for the smaller flag block (sec:packing). -/
variable [Fintype F] [CharP F 2] (r : Root F)

include r in
/-- Sum the costs over all possible selector values to obtain one controlled action. -/
lemma byClass [Fintype A] [Fintype I] {n : ℕ} (w : Width F A n)
    (h : Knows a l) {j : X → I} (v : Lookup a j) (g : I → A →ₗ[F] A) :
    Can a (Fintype.card I * (n*4)) (fun b => Applied b l (fun x => g (j x))) := by
  let d (i : I) (x : X) : Dual F A := if j x = i then l x else 0
  have t (i : I) : Can a (n*4) (fun b => Knows b (d i)) :=
    switch r w h v (· = i)
  refine (Can.each (R:=fun i b => Knows b (d i)) t).map ?_
  intro b _ f z
  refine (Seen.sum (u:=fun i x => d i x (g i z)) fun i => f i _).congr ?_
  intro x
  rw [sum_eq_single (j x)]
  · simp [d]
  · exact fun i _ ne => by simp [d,Ne.symm ne]
  · simp

/-- Fix one mode for each kind of flag action. -/
def representative : Kind → Mode
  | .line => .line
  | .full => .full
  | .prior => .prior 0
  | .skip => .skip

omit [Fintype F] [CharP F 2] in
/-- The middle block depends only on the kind of mode. -/
lemma flag_eq (i : Side) (m : Mode) :
    middle (F:=F) i (representative (kind m)) = middle i m := by
  cases m <;> rfl

include r in
/-- Bound the flag cost using the four mode kinds. -/
lemma middle_seen {m : X → Mode} {l : X → Dual F (Flags F)}
    (i : Side) (h : Knows a l) (v : Lookup a m) :
    Can a (1240*4) (fun b => Applied b l (fun x => (middle i (m x)).ker)) := by
  have t := byClass r Width.flags h (v.map kind)
    (fun k => (middle i (representative k)).ker)
  rw [Wiring.kinds] at t
  simp only [flag_eq] at t
  exact t

end

/-! The full controlled kernel and then any one block. -/
variable [Fintype F] [CharP F 2] (r : Root F)
variable {q : X → Prompt F} (d : Control F) (i : Side)
    {l : X → Dual F (Vault F)}

include r in
/-- Combine the geometry and flag costs for the full kernel (sec:packing). -/
lemma kernel_seen (h : Knows a l)
    (v : Lookup a (fun x => (Slot.mode d (q x),Slot.tag d (q x))))
    (g : View a (fun x => Slot.dir (q x))) :
    Can a (2836*4) (fun b => Applied b l (fun x => (one d i).kern (q x))) := by
  have s := middle_seen r i h.snd.fst (v.map Prod.fst)
  have t := third_seen r d i h.snd.snd v g
  refine (s.pair t).map ?_
  rintro b hb ⟨x,y⟩
  have z := (h.fst.mono hb).comp (pilot i).ker
  exact Applied.prod (f:=l) (A:=Sides F) (B:=Flags F × Details F)
    (p:=fun _ => (pilot (F:=F) i).ker)
    (q:=fun u => ((second d i (q u).1).ker).prodMap
      (third d i (q u).1 (q u).2.1).ker) z
        (Applied.prod (f:=fun u => (l u).comp (LinearMap.inr F (Sides F)
        (Flags F × Details F))) x y)

include r in
/-- The same budget suffices for each single cut (sec:packing). -/
theorem cut (j : Fin 3) (h : Knows a l)
    (v : Lookup a (fun x => (Slot.mode d (q x),Slot.tag d (q x))))
    (g : View a (fun x => Slot.dir (q x))) :
    Can a (2836*4) (fun b => Applied b l (fun x => (one d i).cut j (q x))) := by
  refine (kernel_seen r d i h v g).map fun b _ k => ?_
  exact fun z => k ((one d i).piece j z)

end MIPStar.GapFormal.ScalePrice.Reference
