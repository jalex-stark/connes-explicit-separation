import Connes.GapFormal.QuadIncidence
import Mathlib.Data.Sym.Card

/-! costpower.tex eq:quadratic. Pairwise uniform evaluation on affine graphs. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
open ScalePrice ScalePrice.Wire

section
variable {M F : Type} [Fintype M] [Field F]

section

/-- Coefficients of an affine function. -/
abbrev Aff (M F : Type) := F × (M → F)

/-- Evaluate the linear part of an affine function. -/
def linear (l x : M → F) := ∑ j, l j*x j

/-- Evaluate an affine function including its constant. -/
def ev (l : Aff M F) (x : M → F) := l.1 + linear l.2 x

/-- Affine evaluation is additive in the coefficients. -/
lemma ev_add (l k : Aff M F) (x : M → F) :
    ev (l+k) x = ev l x + ev k x := by
  simp only [ev,linear,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
  ring

/-- Interpolate arbitrary values at two distinct inputs by an affine function. -/
theorem two_values {x y : M → F} (ne : x ≠ y) (a b : F) :
    ∃ l : Aff M F, ev l x = a ∧ ev l y = b := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  let m := (a-b)/(x i-y i)
  refine ⟨(b-m*y i,fun j => if i = j then m else 0),?_⟩
  have e : m*(x i-y i) = a-b := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  simp only [ev,linear,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  constructor
  · linear_combination e
  · ring

variable [Fintype F] [DecidableEq M]

/-- Uniform affine coefficients give pairwise uniform evaluations. -/
theorem graph_law : Letters (Draw.uniform (Aff M F)) (fun t i => ev i t) := by
  constructor
  · intro x f
    refine Lists.push (fun i : Aff M F => ev i x) (fun a b => ev_add a b x) ?_ f
    intro b
    exact ⟨(b,0),by simp [ev,linear]⟩
  · intro x y ne f
    rw [← uniform_prod (fun z : F × F => f z.1 z.2)]
    refine Lists.push (fun i : Aff M F => (ev i x,ev i y)) ?_ ?_
      (fun z => f z.1 z.2)
    · exact fun i j => Prod.ext (ev_add i j x) (ev_add i j y)
    · rintro ⟨a,b⟩
      obtain ⟨l,e,g⟩ := two_values ne a b
      exact ⟨l,Prod.ext e g⟩

end

/-! Affine graph in the last variable and its complement. -/
section

/-- Position of the grid, separating its last coordinate. -/
abbrev Site (M F : Type) := (M → F) × F

/-- Positions off the inspected graph. -/
abbrev Other (M F : Type) [Field F] := (M → F) × Fˣ

/-- Encode a site by adjoining its last coordinate. -/
def coords (t : Site M F) : Option M → F
  | none => t.2
  | some i => t.1 i

omit [Fintype M] in
omit [Field F] in
/-- The extended coordinate vector determines the site. -/
lemma coords_inj : Function.Injective (coords (M:=M) (F:=F)) := by
  intro x y e
  exact Prod.ext (funext fun i => congrFun e (some i)) (congrFun e none)

/-- List points off the chosen affine graph using a nonzero vertical offset. -/
def outside (h : Aff M F) (t : Other M F) : Site M F :=
  (t.1,ev h t.1 + t.2.val)

/-- Each outside point occurs at most once. -/
lemma outside_inj (h : Aff M F) : Function.Injective (outside h) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ e
  obtain ⟨e',k⟩ := Prod.mk.inj e
  dsimp only at e' k
  subst u
  exact Prod.ext rfl (Units.ext (add_left_cancel k))

/-- Affine equation of the graph. -/
def plane (h : Aff M F) : Aff (Option M) F :=
  (-h.1,fun i => Option.elim i 1 (fun j => -h.2 j))

/-- The graph equation evaluates to the signed vertical displacement. -/
lemma plane_eq (h : Aff M F) (t : Site M F) :
    ev (plane h) (coords t) = t.2-ev h t.1 := by
  simp only [ev,linear,Fintype.sum_option,plane,Option.elim_none,Option.elim_some,coords,
    one_mul,neg_mul,sum_neg_distrib]
  ring

variable [Fintype F] [DecidableEq F] [DecidableEq M]

/-- Inspect the graph and expose its complement by nonzero offsets. -/
def inspect (M F : Type) [Fintype M] [DecidableEq M] [Field F] [Fintype F] [DecidableEq F] :
    Screen (Aff M F) (Site M F) (M → F) (Other M F) (Fintype.card F) :=
  graph_law.screen outside outside_inj

/-- Count all outside positions. -/
theorem outside_count : Fintype.card (Other M F) =
    Fintype.card F ^ Fintype.card M * (Fintype.card F - 1) := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_units]

end

/-! Compressed quadratic coefficient array indexed by
unordered pairs. -/
section
variable [DecidableEq M]

/-- One quadratic monomial per unordered pair, including squares. -/
def mon (x : M → F) : Sym2 M → F :=
  Sym2.lift ⟨fun i j => x i*x j,fun _ _ => mul_comm _ _⟩

/-- Product of two linear forms, grouped by monomial. -/
def coeff (l k : M → F) (s : Sym2 M) :=
  ∑ z : M × M, if Sym2.mk z = s then l z.1*k z.2 else 0

/-- Recover the product of two linear forms from the compressed quadratic coefficients. -/
lemma expand (l k x : M → F) :
    linear (coeff l k) (mon x) = linear l x * linear k x := by
  simp only [linear,coeff,Finset.sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,if_true,mon,Sym2.lift_mk,Fintype.sum_prod_type,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

/-- Linear and quadratic coefficients without the constant term. -/
abbrev Tail (M F : Type) := (M → F) × (Sym2 M → F)

/-- Evaluate the linear and quadratic terms of an address. -/
def tail (e : Tail M F) (x : M → F) :=
  linear e.1 x + linear e.2 (mon x)

omit [DecidableEq M] in
/-- Linear evaluation preserves addition of coefficient vectors. -/
lemma linear_add (a b x : M → F) :
    linear (a+b) x = linear a x + linear b x := by
  simp only [linear,Pi.add_apply,add_mul,sum_add_distrib]

omit [DecidableEq M] in
/-- Tail evaluation preserves addition of addresses. -/
lemma tail_add (a b : Tail M F) (x : M → F) :
    tail (a+b) x = tail a x + tail b x := by
  simp only [tail,Prod.fst_add,Prod.snd_add,linear_add]
  ring

/-- Nonconstant coefficients of the product of two affine functions. -/
def perturb (l k : Aff M F) : Tail M F :=
  (fun i => l.1*k.2 i + k.1*l.2 i,coeff l.2 k.2)

/-- Realize an arbitrary product of affine forms in this array. -/
theorem product (l k : Aff M F) (x : M → F) :
    l.1*k.1 + tail (perturb l k) x = ev l x * ev k x := by
  have e : linear (perturb l k).1 x = l.1*linear k.2 x + k.1*linear l.2 x := by
    simp only [linear,perturb,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [tail,e]
  change _ + (_ + linear (coeff l.2 k.2) (mon x)) = _
  rw [expand,ev,ev]
  ring

end

/-! Local projections preserve both uniform marginal laws. -/
section
variable {O I C X : Type} [Fintype I] [Fintype C] [Fintype X] [Nonempty X]
  {p : Draw I} {z : O → I → C}

/-- Uniform local projections preserve pairwise independence. -/
theorem Letters.project [Nonempty C] (h : Letters p z) (f : O → C → X)
    (e : ∀ o u, (Draw.uniform C).E (fun y => u (f o y)) = (Draw.uniform X).E u) :
    Letters p (fun o i => f o (z o i)) := by
  constructor
  · intro a u
    exact (h.one a (fun x => u (f a x))).trans (e a u)
  · intro a b ne u
    rw [h.two _ _ ne (fun x y => u (f a x) (f b y))]
    simp_rw [e b (u _)]
    exact e a (fun x => (Draw.uniform X).E (u x))

/-- Restrict pairwise uniform letters along an injective index map. -/
theorem Letters.reindex {R : Type} [Nonempty C] (h : Letters p z)
    (f : R → O) (e : Function.Injective f) :
    Letters p (fun r => z (f r)) :=
  ⟨fun a => h.one (f a),fun _ _ ne => h.two _ _ (e.ne ne)⟩

variable [Fintype F] [AddCommGroup C]

/-- Output can truncate the constant term by an additive surjection. A further balanced recoding
allows arbitrary names for the letters. -/
structure Projection (F C X : Type) [Field F] [AddCommGroup C] [Fintype C]
    [Fintype X] [Nonempty X] where
  π : F →+ C
  onto : Function.Surjective π
  name : C → X
  law : ∀ f, (Draw.uniform C).E (fun c => f (name c)) = (Draw.uniform X).E f

/-- Adding a fixed shift before projecting preserves the uniform output. -/
lemma Projection.affine (d : Projection F C X) (c : C) {v : F} (hv : v ≠ 0) (f : X → ℝ) :
    (Draw.uniform F).E (fun t => f (d.name (c + d.π (v*t)))) = (Draw.uniform X).E f := by
  refine (uniform_equiv (Equiv.mulLeft₀ v hv) (fun t => f (d.name (c+d.π t)))).trans ?_
  rw [Lists.push d.π (map_add d.π) d.onto (fun a => f (d.name (c+a)))]
  exact (uniform_equiv (Equiv.addLeft c) (fun a => f (d.name a))).trans (d.law f)

end

/-! Product perturbation fixes the inspected graph. -/
variable {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  (d : Projection F C X)

section

/-- Coefficients, with optional compression of the constant term. -/
abbrev Address (M F C : Type) := C × Tail (Option M) F

/-- Evaluate the address before applying the final output projection. -/
def raw (i : Address M F C) (t : Site M F) :=
  i.1 + d.π (tail i.2 (coords t))

/-- Addressed word at all positions. -/
def word (i : Address M F C) (t : Site M F) := d.name (raw d i t)

variable [DecidableEq M]

/-- Change the address by a multiple of the inspected graph equation. -/
def shift (h : Aff M F) (l : Aff (Option M) F) : Address M F C :=
  (d.π ((plane h).1*l.1),perturb (plane h) l)

/-- Compute the raw change under a product perturbation. -/
theorem move (h : Aff M F) (i : Address M F C) (l : Aff (Option M) F) (t : Site M F) :
    raw d (i+shift d h l) t =
      raw d i t + d.π ((t.2-ev h t.1)*ev l (coords t)) := by
  rw [← plane_eq,← product]
  simp only [raw,Prod.fst_add,Prod.snd_add,shift,tail_add,map_add]
  abel

/-- The perturbation fixes every inspected letter. -/
lemma fixed (h : Aff M F) (i : Address M F C) (l : Aff (Option M) F) (t : M → F) :
    word d (i+shift d h l) (t,ev h t) = word d i (t,ev h t) := by
  simp only [word,move,sub_self,zero_mul,map_zero,add_zero]

/-- At an outside site the change is a nonzero multiple of a fresh affine value. -/
lemma vary (h : Aff M F) (i : Address M F C) (l : Aff (Option M) F) (t : Other M F) :
    word d (i+shift d h l) (outside h t) =
      d.name (raw d i (outside h t) + d.π (t.2.val * ev l (coords (outside h t)))) := by
  simp only [word,move,outside,add_sub_cancel_left]

end

/-! Close the independent refresh hypothesis by translation. -/
variable [Fintype F] [DecidableEq F] [DecidableEq M]

section

/-- Randomly translate the coefficients by a product of two affine forms. -/
def refill (h : Aff M F) :
    Refill ((inspect M F).see h) ((inspect M F).rest h) (word d) (Aff (Option M) F) where
  p := Draw.uniform _
  go i l := i + shift d h l
  fixed := fixed d h
  steady f := by
    rw [Draw.flip]
    refine (Draw.cong _ (g := fun _ => (Draw.uniform (Address M F C)).E f) ?_).trans
      (Draw.const ..)
    exact fun l => uniform_equiv (Equiv.addRight (shift d h l)) f
  fresh i := by
    change Letters _ (fun t l => word d (i+shift d h l) (outside h t))
    simp only [vary]
    exact (graph_law.reindex (fun t => coords (outside h t))
      (coords_inj.comp (outside_inj h))).project
        (fun t a => d.name (raw d i (outside h t) + d.π (t.2.val*a)))
        (fun t f => d.affine _ t.2.ne_zero f)

omit [Field F] [AddCommGroup C] [DecidableEq F] in
/-- Count the compressed quadratic addresses including the projected constant. -/
theorem address_card :
    Fintype.card (Address M F C) = Fintype.card C *
      (Fintype.card F ^ (Fintype.card M+1) *
        Fintype.card F ^ Nat.choose (Fintype.card M+2) 2) := by
  simp only [Address,Tail,Fintype.card_prod,Fintype.card_fun,Sym2.card,Fintype.card_option]

end

/-! Independent quadratic power on explicit short addresses. -/
section
variable {A B E Y : Type} [AddCommGroup E] [Fintype E]
  [Fintype Y] [Nonempty Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (e : Projection F E Y)
  {δ r v : ℝ} {G : Game X Y A B}

/-- Actual uniform game on the two coefficient arrays. -/
def powered (M : Type) [Fintype M] [DecidableEq M] (G : Game X Y A B) :=
  game G (word (M:=M) d) (word (M:=M) e)

/-- Power theorem with a rational free parameter r, avoiding roundoff in the optimized square
roots. -/
theorem quadratic (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (hv : 0 ≤ v)
    (cert : ((1-r)*Fintype.card F + 2*r)*(1-v) ≤
      ((Fintype.card F : ℝ)^Fintype.card M * (Fintype.card F-1:ℝ)) * (r*(1-r)*δ) * v) :
    (powered d e M G).qValue ≤ v := by
  refine bound (G:=G) (x:=word (M:=M) d) (y:=word (M:=M) e) (inspect M F)
    (refill d) (refill e) g cmp ht hq hd hr hu (by positivity) hv ?_
  rw [outside_count,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  exact cert

end

/-! costpacked.tex sec:packed. Pairwise independence across all positions before inspection. -/

/-- Add an affine perturbation with no quadratic coefficients. -/
def addLinear (l : Aff (Option M) F) : Address M F C :=
  (d.π l.1,l.2,0)

omit [DecidableEq F] [Fintype F] [DecidableEq M] in
/-- Compute the resulting change of the projected word. -/
lemma plus (i : Address M F C) (l : Aff (Option M) F) (t : Site M F) :
    word d (i+addLinear d l) t =
      d.name (raw d i t + d.π (ev l (coords t))) := by
  simp only [word,raw,Prod.fst_add,Prod.snd_add,addLinear,tail_add,map_add]
  simp only [tail,ev,linear,Pi.zero_apply,zero_mul,sum_const_zero,add_zero,map_add]
  congr 1
  abel

omit [DecidableEq F] in
/-- Affine perturbations give pairwise uniform letters at every pair of sites. -/
lemma linearLaw (i : Address M F C) :
    Letters (Draw.uniform (Aff (Option M) F)) (fun t l => word d (i+addLinear d l) t) := by
  simp only [plus]
  refine (graph_law.reindex coords coords_inj).project
    (fun t a => d.name (raw d i t + d.π a)) ?_
  intro t f
  simpa only [one_mul] using d.affine (raw d i t) one_ne_zero f

omit [DecidableEq F] in
/-- The uniform address itself gives pairwise independent uniform letters. -/
theorem allLetters :
    Letters (Draw.uniform (Address M F C)) (fun t i => word d i t) := by
  have rand (f : Address M F C → ℝ) :
      (Draw.uniform (Address M F C)).E f =
        (Draw.uniform (Address M F C)).E fun i =>
          (Draw.uniform (Aff (Option M) F)).E fun l => f (i+addLinear d l) := by
    rw [Draw.flip]
    refine Eq.symm ((Draw.cong _ (g := fun _ => (Draw.uniform (Address M F C)).E f)
      ?_).trans (Draw.const ..))
    exact fun l => uniform_equiv (Equiv.addRight (addLinear d l)) f
  constructor
  · intro t f
    rw [rand]
    exact (Draw.cong _ (fun i => (linearLaw d i).one t f)).trans (Draw.const ..)
  · intro t u ne f
    rw [rand]
    exact (Draw.cong _ (fun i => (linearLaw d i).two t u ne f)).trans (Draw.const ..)

end

/-! The 100-bit and 98-bit independent powers. -/
variable {F : Type} [Field F]
variable {C X : Type} [AddCommGroup C] [Fintype C] [Fintype X] [Nonempty X]
  (d : Projection F C X)
variable [Fintype F] [DecidableEq F]
variable {A B E Y : Type} [AddCommGroup E] [Fintype E]
  [Fintype Y] [Nonempty Y] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  (e : Projection F E Y)
  {δ r v : ℝ} {G : Game X Y A B}

omit [Field F] [DecidableEq F] [AddCommGroup C] in
/-- Count the short addresses for an output projection of the specified width. -/
lemma short_size (q : Fintype.card F = 1024) {k : ℕ} (n : Fintype.card C = 2^k) :
    Fintype.card (Address (Fin 2) F C) = 2^(k+90) := by
  rw [address_card,Fintype.card_fin,q,n,pow_add 2 k 90]
  norm_num [Nat.choose]

omit [Field F] [DecidableEq F] in
/-- The short quadratic domain has exactly two to the thirtieth sites. -/
lemma sites_size (q : Fintype.card F = 1024) :
    Fintype.card (Site (Fin 2) F) = 2^30 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,q]
  norm_num

/-- The power used before the overfull exceptions. -/
theorem second (q : Fintype.card F = 1024) (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-1/24000) :
    (powered d e (Fin 2) G).qValue ≤ 49/2000 := by
  refine quadratic (M:=Fin 2) d e g cmp ht hq (by norm_num)
    (r:=24/25) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [q,Fintype.card_fin]
  norm_num

/-- Sharper value at the published input gap. -/
theorem second_packed (q : Fintype.card F = 1024) (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-20986/100000/4900) :
    (powered d e (Fin 2) G).qValue ≤ 2373/100000 := by
  refine quadratic (M:=Fin 2) d e g cmp ht hq (by norm_num)
    (r:=24/25) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [q,Fintype.card_fin]
  norm_num

end MIPStar.GapFormal.Power
