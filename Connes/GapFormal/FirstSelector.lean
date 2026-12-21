import Connes.GapFormal.FirstPosition

/-! costfirst.tex. Seven named coordinates of the powered Ticket game (sec:intermediate). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.First
open Signal (Draw)
open Wire Finset SumTest Power
open scoped Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {F : Type} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
local notation "Par" => (Draw.uniform F)
local notation "↑₂" => (algebraMap (ZMod 2) F)

section
variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

section

/-- Select seven coordinates from the binary basis. -/
def seven : Fin 7 ↪ Fin 18 := Fin.castLEEmb (by decide)
/-- Read the seven chosen bits of a field element. -/
def keep (x : F) : Hash.Bits := fun i => e.equivFun x (seven i)
/-- Project a field value onto the 128 question symbols. -/
def address : Projection F F (Fin 128) where
  π := AddMonoidHom.id _
  onto := Function.surjective_id
  name := fun x => Hash.rename (keep e x)
  law u := by
    have h (x y : F) : keep e (x+y) = keep e x + keep e y := by
      funext j; simp only [keep,map_add,Pi.add_apply]
    have k : Function.Surjective (keep e) := by
      intro a
      refine ⟨e.equivFun.symm (Function.extend seven a 0),?_⟩
      unfold keep
      rw [LinearEquiv.apply_symm_apply]
      exact funext fun i => seven.injective.extend_apply _ _ i
    exact (Lists.push (keep e) h k (fun b => u (Hash.rename b))).trans
      (uniform_equiv Hash.rename u)

/-- Address type for the first quadratic power. -/
abbrev Addr (F : Type) := Seed.Addr F
/-- Four-valued answers at all sites of the first power. -/
abbrev Record (F : Type) := Seed.Domain F → Fin 4
/-- Quadratic power of the recoded Ticket game. -/
def original [DecidableEq F] := powered (address e) (address e) (Fin 16) Seed.G

omit [CharP F 2] in
/-- Preserve the commuting witness data in the powered game. -/
theorem perfect [DecidableEq F] : Mirrors (original e).V := Seed.mirrors _

/-- Letter sampled from the quadratic address at a position. -/
def letter (a : Addr F) := word (M:=Fin 16) (address e) a

omit [CharP F 2] in
/-- Acceptance is equivalent to winning the recoded game at every position. -/
lemma accepts [DecidableEq F] (a b : Addr F) (u v : Record F) :
    (original e).V a b u v = true ↔
      ∀ s, Seed.G.V (letter e a s) (letter e b s) (u s) (v s) = true := by
  unfold original powered game
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

end

/-! Polynomial extensions of the seven observed bits of an address (sec:intermediate). -/

/-- Use the appropriate quadratic extractor for each bit of a symbol. -/
def splitBit (i : Fin 2) (x : F) := if i = 0 then r.high x else Root.low x
/-- Extract a binary coordinate polynomial from the point variables. -/
def input (z : Wide.V F) (i : Axis) (j : Fin 18) :=
  splitBit r (part j).2 (z (slot (i,(part j).1)))
/-- Form a Frobenius conjugate of a coordinate using the bit polynomials. -/
def liftCoord (z : Wide.V F) (t : Fin 18) (i : Axis) :=
  ∑ j, frob F t (e j)*input r z i j
/-- Apply the designated Frobenius iterate to the address coefficients. -/
def liftAddr (a : Addr F) (t : Fin 18) : Addr F :=
  (frob F t a.1,(frob F t ∘ a.2.1,frob F t ∘ a.2.2))

/-- Evaluate the transformed quadratic address on the lifted point coordinates. -/
def value (a : Addr F) (z : Wide.V F) (t : Fin 18) :=
  frob F t a.1 + tail (liftAddr a t).2 (liftCoord r e z t)
/-- Extend an observed address bit using the trace dual. -/
def pointBit (a : Addr F) (z : Wide.V F) (i : Fin 7) :=
  ∑ t : Fin 18, frob F t (e.traceDual (seven i))*value r e a z t

omit [Fintype F] in
/-- The bit extractor agrees with the code on legal symbols. -/
lemma split_exact (i : Fin 2) (a : Fin 4) :
    splitBit r i (r.sym a) = ↑₂ (code a i) := by
  fin_cases i
  · exact r.pack_high _
  · exact r.pack_low _

omit [Fintype F] in
/-- The lifted coordinate has the required Frobenius value on the grid. -/
lemma coord_exact (x : Cells) (t : Fin 18) :
    liftCoord r e (grid r x) t = frob F t ∘ coords (position e x) := by
  funext i
  simp only [liftCoord,Function.comp_apply,raised_coord e x i t,input,grid,split_exact,bits]

omit [Fintype F] [Algebra (ZMod 2) F] in
/-- Frobenius commutes with each quadratic monomial. -/
lemma lifted (x : Axis → F) (t : Fin 18) (s : Sym2 Axis) :
    mon (frob F t ∘ x) s = frob F t (mon x s) := by
  induction s using Sym2.inductionOn with
  | _ i j => simp only [mon,Sym2.lift_mk,Function.comp_apply,map_mul]

/-- On the grid the lifted address evaluates to the conjugated raw value. -/
lemma value_exact (a : Addr F) (x : Cells) (t : Fin 18) :
    value r e a (grid r x) t = frob F t (raw (address e) a (position e x)) := by
  rw [value,coord_exact]
  change _ = frob F t (a.1+tail a.2 (coords (position e x)))
  simp only [tail,liftAddr,Power.linear,lifted,Function.comp_apply,map_add,map_sum,map_mul]

/-- The extended address bit agrees with the sampled bit on every grid point. -/
theorem bit_exact (q : Fintype.card F = 2^18) (a : Addr F) (x : Cells) (i : Fin 7) :
    pointBit r e a (grid r x) i = ↑₂ (Hash.rename.symm (letter e a (position e x)) i) := by
  have k : letter e a (position e x) =
      Hash.rename (keep e (raw (address e) a (position e x))) := rfl
  simp only [pointBit,value_exact,k,Equiv.symm_apply_apply,keep,projection_formula e q]

end

/-! Products along paths and the two input polynomials (sec:intermediate). -/
section

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]

variable {n m : ℕ} {f g : F → F} {I : Type}

/-- Multiplication by a constant preserves a degree bound. -/
lemma scale (a : F) (h : Degree n f) : Degree n (fun t => a*f t) := by
  simpa only [zero_add] using (Degree.const 0 a).mul h

/-- Bound the degree of a product over a finite subset. -/
lemma finite_product (v : I → F → F) (h : ∀ i, Degree n (v i)) (s : Finset I) :
    Degree (#s*n) (fun t => ∏ i ∈ s, v i t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using Degree.const (#(∅:Finset I)*n) (1:F)
  | @insert i s k ih =>
    simp only [card_insert_of_notMem k,add_mul,one_mul,prod_insert k,add_comm (#s*n)]
    exact (h i).mul ih

/-- Bound the degree of a product over the full index type. -/
lemma prod_all [Fintype I] (v : I → F → F) (h : ∀ i, Degree n (v i)) :
    Degree (Fintype.card I*n) (fun t => ∏ i, v i t) := by
  simpa only [card_univ] using finite_product v h univ

/-- Uniform bound on the degree in each separate coordinate. -/
def Individual (n : ℕ) (f : Wide.V F → F) : Prop :=
  ∀ j : Fin 153, ∀ z : Wide.V F, Degree n (fun t => f (Function.update z j t))

/-- A single-coordinate update is affine in its replacement value. -/
lemma smUpdate (x : Wide.V F) (i j : Fin 153) :
    Degree 1 (fun t => Function.update x i t j) := by
  by_cases k : j = i
  · subst j
    rw [show (fun t => Function.update x i t i) = id from
      funext fun t => Function.update_self i t x]
    exact Degree.identity
  simp only [Function.update_of_ne k]
  exact Degree.const 1 _

/-- Applying a bit extractor to an affine input gives degree at most two. -/
lemma split_degree (r : Root F) (i : Fin 2) (h : Degree 1 f) :
    Degree 2 (fun t => splitBit r i (f t)) := by
  have k : Degree 2 (fun t => Root.low (f t)) := (h.pow 2).add (h.mono (by decide))
  by_cases e : i = 0
  · simp only [splitBit,if_pos e]
    exact (h.mono (by decide : 1 ≤ 2)).add (scale r.val k)
  simp only [splitBit,if_neg e]
  exact k

end

/-! Lifted letter bits have degree at most four on every affine path (sec:intermediate). -/
section

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Quadratic monomials of the lifted coordinates have degree at most four. -/
lemma monomial (g : F → Axis → F) (h : ∀ i, Degree 2 (fun t => g t i)) (s : Sym2 Axis) :
    Degree 4 (fun t => mon (g t) s) := by
  induction s using Sym2.inductionOn with
  | _ i j =>
    simp only [mon,Sym2.lift_mk]
    exact (h i).mul (h j)

omit [CharP F 2] [Algebra (ZMod 2) F] [Fintype F] in
/-- A quadratic address on the lifted path has degree at most four. -/
lemma quadratic_path (a : Addr F) (g : F → Axis → F)
    (h : ∀ i, Degree 2 (fun t => g t i)) :
    Degree 4 (fun t => a.1+tail a.2 (g t)) := by
  refine (Degree.const 4 a.1).add (Degree.add ?_ ?_)
  · exact Degree.sum (v:=fun i t => a.2.1 i*g t i)
      (fun i => scale _ ((h i).mono (by decide)))
  · exact Degree.sum (v:=fun s t => a.2.2 s*mon (g t) s)
      (fun s => scale _ (monomial g h s))

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))
variable (z : F → Wide.V F) (h : ∀ i, Degree 1 (fun t => z t i))

include h
omit [Fintype F] in
/-- Each lifted coordinate has degree at most two along an affine path. -/
lemma coord_degree (u : Fin 18) (i : Axis) :
    Degree 2 (fun t => liftCoord r e (z t) u i) :=
  Degree.sum (v:=fun j t => frob F u (e j)*input r (z t) i j)
    (fun _ => scale _ (split_degree r _ (h _)))

/-- The extended question bits have degree at most four along an affine path. -/
theorem bit_degree (a : Addr F) (j : Fin 7) :
    Degree 4 (fun t => pointBit r e a (z t) j) := by
  refine Degree.sum (v:=fun u t => frob F u (e.traceDual (seven j))*value r e a (z t) u)
    fun u => scale _ ?_
  exact quadratic_path (liftAddr a u) (fun t => liftCoord r e (z t) u) (coord_degree r e z h u)

end

/-! Indicators for field letters given by seven bits (sec:intermediate). -/
section

/-- Linear selector for one binary value. -/
def gate (b : Bit) (x : F) := if b = 0 then 1+x else x

omit [Fintype F] in
/-- The selector tests equality on binary inputs. -/
lemma gate_exact (a b : Bit) : gate a (↑₂ b) = if a = b then 1 else 0 := by
  rcases binary a with h|h <;> rcases binary b with k|k <;> simp [gate,h,k,cancel]

/-- Multiply the selectors to recognize a bit pattern. -/
def pattern {n : ℕ} (a : Fin n → Bit) (x : Fin n → F) :=
  ∏ j : Fin n, gate (a j) (x j)

omit [Fintype F] in
/-- The product selects exactly the specified pattern. -/
lemma pattern_exact {n : ℕ} (a b : Fin n → Bit) :
    pattern a (fun i => ↑₂ (b i)) = if a = b then 1 else 0 := by
  simp only [pattern,gate_exact]
  split
  next h => subst a; simp
  next h =>
    obtain ⟨i,k⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg k)

omit [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] in
/-- Bound the pattern degree by the sum over bit positions. -/
lemma pattern_degree {n d : ℕ} (a : Fin n → Bit) (x : F → Fin n → F)
    (h : ∀ j, Degree d (fun t => x t j)) :
    Degree (n*d) (fun t => pattern a (x t)) := by
  rw [show n*d = Fintype.card (Fin n)*d by rw [Fintype.card_fin]]
  refine prod_all (fun i t => gate (a i) (x t i)) fun i => ?_
  by_cases k : a i = 0
  · simp only [gate,if_pos k]; exact (Degree.const d 1).add (h i)
  simp only [gate,if_neg k]
  exact h i

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

/-- Polynomial indicator of one of the 128 question letters. -/
def flags (a : Addr F) (z : Wide.V F) (u : Fin 128) :=
  pattern (Hash.rename.symm u) (pointBit r e a z)

/-- The indicator selects the true address letter on the grid. -/
lemma flags_exact (q : Fintype.card F = 2^18) (a : Addr F) (x : Cells) (u : Fin 128) :
    flags r e a (grid r x) u = if u = letter e a (position e x) then 1 else 0 := by
  have k := funext (bit_exact r e q a x)
  rw [flags,k,pattern_exact]
  simp only [EmbeddingLike.apply_eq_iff_eq]

/-- The seven-bit question indicators have degree at most 28. -/
lemma flags_degree (z : F → Wide.V F) (h : ∀ i, Degree 1 (fun t => z t i))
    (a : Addr F) (u : Fin 128) : Degree 28 (fun t => flags r e a (z t) u) :=
  pattern_degree _ (fun t => pointBit r e a (z t)) (bit_degree r e z h a)

end

/-! Two comparison bits, interpolated independently on each side (sec:intermediate). -/
section

/-- The same two comparison maps are used at all positions. -/
structure Check where
  bit : Bool → Fin 2 → Fin 128 → Fin 128 → Fin 4 → Bit
  win : ∀ x y a b, Seed.G.V x y a b = true ↔
    ∀ i, bit false i x y a = bit true i x y b

/-- Construct the two comparison bits from the recoded verifier. -/
lemma checks : Nonempty Check := by
  obtain ⟨f,g,h⟩ := Seed.summary
  let l : Seed.Label ≃ Digit := Fintype.equivOfCardEq (by
    simp only [Seed.Label,Digit,Bit,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,
      Fintype.card_fin,ZMod.card]
    decide)
  refine ⟨fun d i x y a => if d then l (g x y a) i else l (f x y a) i,?_⟩
  intro x y a b
  rw [h,← l.injective.eq_iff,funext_iff]
  rfl

/-- Pair of first-power question addresses. -/
abbrev Pair (F : Type) := Addr F × Addr F

variable (r : Root F) (e : Frame F)
local notation "Pts" => (Draw.uniform (Wide.V F))

variable (c : Check)
/-- Interpolate a comparison bit in the two question letters. -/
def tab (d : Bool) (i : Fin 2) (p : Pair F) (z : Wide.V F) (a : Fin 4) :=
  ∑ u, flags r e p.1 z u * ∑ v, flags r e p.2 z v * ↑₂ (c.bit d i u v a)

/-- Also interpolate the local answer by a cubic selector. -/
def summary (d : Bool) (i : Fin 2) (p : Pair F) (z : Wide.V F) (y : F) :=
  ∑ a, tab r e c d i p z a*(1+(y+r.sym a)^3)

/-- The table gives the required bit for the actual questions on the grid. -/
lemma tab_exact (q : Fintype.card F = 2^18) (d : Bool) (i : Fin 2) (p : Pair F)
    (x : Cells) (a : Fin 4) :
    tab r e c d i p (grid r x) a =
      ↑₂ (c.bit d i (letter e p.1 (position e x)) (letter e p.2 (position e x)) a) := by
  simp [tab,flags_exact r e q]

/-- The summary reproduces that bit on the grid for a legal answer symbol. -/
theorem summary_exact (q : Fintype.card F = 2^18) (d : Bool) (i : Fin 2) (p : Pair F)
    (x : Cells) (a : Fin 4) :
    summary r e c d i p (grid r x) (r.sym a) =
      ↑₂ (c.bit d i (letter e p.1 (position e x)) (letter e p.2 (position e x)) a) := by
  simp [summary,r.select,tab_exact r e c q]

end

/-! The grid product is both a selector and interpolation kernel (sec:intermediate). -/

section
omit [Fintype F] [Algebra (ZMod 2) F] [CharP F 2]

/-- Product of the cubic selectors in all 153 coordinates. -/
def mark (a z : Wide.V F) := ∏ i, (1+(a i+z i)^3)

/-- Exchanging the two arguments preserves the product. -/
lemma symm (x y : Wide.V F) : mark x y = mark y x := by
  simp only [mark,add_comm (x _)]

/-- The selector product has degree at most 459 on affine lines. -/
lemma mark_path (a : Wide.V F) (z : F → Wide.V F)
    (h : ∀ i, Degree 1 (fun t => z t i)) :
    Degree 459 (fun t => mark a (z t)) := by
  have i := prod_all (fun i : Fin 153 => fun t => 1+(a i+z t i)^3) (n:=3)
    (fun i => (Degree.const 3 _).add (((Degree.const 1 _).add (h i)).pow 3))
  rw [Fintype.card_fin] at i
  exact i

/-- Its individual degree is at most three. -/
lemma mark_small (a : Wide.V F) : Individual 3 (mark a) := by
  intro j z
  let k := ∏ i ∈ univ.erase j, (1+(a i+z i)^3)
  have h (t : F) : mark a (Function.update z j t) = (1+(a j+t)^3)*k := by
    rw [mark,← mul_prod_erase _ _ (mem_univ j),Function.update_self]
    exact congrArg _ (prod_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1])
  simp_rw [h]
  exact ((Degree.const 3 1).add (((Degree.const 1 (a j)).add Degree.identity).pow 3)).mul
    (Degree.const 0 k)

end
variable (r : Root F)
omit [Fintype F] in

/-- On the embedded grid the product selects a single cell array. -/
lemma select (x y : Cells) : mark (grid r x) (grid r y) = if x = y then 1 else 0 := by
  simp only [mark,grid,r.select]
  split
  next h => subst x; simp
  next h =>
    obtain ⟨i,k⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg k)

end MIPStar.GapFormal.ScalePrice.First
