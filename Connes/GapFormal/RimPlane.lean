import Connes.GapFormal.RimVectors
import Connes.Dinur.BridgePath.Binary

/-! costpacked.tex. Binomial tail and exact one-word balance (sec:packed). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Incidence
open Finset Signal Wire
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

section
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
local notation "U" => Draw.uniform

/-- Words with at most ten exceptional slots. -/
def tiny := (range 11).biUnion (fun i => powersetCard i (univ : Finset Diag))

/-- Count the subsets of a 54-position diagonal of size below eleven. -/
lemma tiny_card : tiny.card ≤ 30495547996 := by
  apply card_biUnion_le.trans
  simp only [card_powersetCard,card_univ,Fintype.card_fin]
  apply le_trans (b:=∑ i ∈ range 11,
    Nat.factorial 54 / (Nat.factorial i * Nat.factorial (54-i)))
  · refine (sum_congr rfl fun i hi => Nat.choose_eq_factorial_div_factorial ?_).le
    rw [mem_range] at hi
    omega
  · simp only [sum_range_succ,sum_range_zero]
    decide +kernel

/-- The fixed nonzero binary coordinate of the field. -/
def digit (x : F) : ZMod 2 := (exists_coordinate F).choose x

/-- A nonzero field multiplier preserves the balance of the chosen bit. -/
lemma digit_mul {a : F} (h : a ≠ 0) (b : ZMod 2) :
    (U F).E (fun d => flag (digit (a*d) = b)) = 1/2 := by
  have hs : Function.Surjective (fun d => digit (a*d)) := by
    intro i
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with hi|hi
    · exact ⟨0,by simp [digit,hi]⟩
    · exact ⟨a⁻¹,by simp [digit,hi,h,(exists_coordinate F).choose_spec]⟩
  have ht (x y : F) : digit (a*(x+y)) = digit (a*x)+digit (a*y) := by
    rw [mul_add,digit,digit,digit,map_add]
  rw [Lists.push _ ht hs (fun t => flag (t = b))]
  simp [Draw.E,Draw.uniform,ZMod.card,flag]

/-! Choose a diagonal working simultaneously for every scalar (sec:packed). -/

/-- Positions yielding a specified bit after multiplication by a field element. -/
def occurrences (a : F) (b : ZMod 2) (d : Diag → F) :=
  univ.filter fun i => digit (a*d i) = b

/-- Unequal binary elements are complements. -/
lemma opposite : ∀ a b : ZMod 2, a ≠ b → a = 1-b := by decide

/-- Bound the lower tail for a fixed nonzero multiplier and bit. -/
lemma rare {a : F} (h : a ≠ 0) (b : ZMod 2) :
    (U (Diag → F)).E (fun d => flag ((occurrences a b d).card < 11)) ≤
      30495547996*(1/2)^54 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (tiny.card:ℝ) ≤ 30495547996 by exact_mod_cast tiny_card) (by norm_num))
  apply union tiny _ (fun s d => ∀ i, digit (a*d i) = if i ∈ s then b else 1-b)
  · intro d hd
    refine ⟨occurrences a b d,mem_biUnion.mpr
      ⟨_,mem_range.mpr hd,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩,fun i => ?_⟩
    simp only [occurrences,mem_filter,mem_univ,true_and]
    split
    · assumption
    · exact opposite _ _ (by assumption)
  · intro s _
    rw [all (fun i x => digit (a*x) = if i ∈ s then b else 1-b)]
    simp only [digit_mul h,prod_const,card_univ,Fintype.card_fin,le_refl]

/-- Failure of the lower count at some nonzero multiplier for a given bit. -/
def off (b : ZMod 2) (d : Diag → F) :=
  ∃ a : F, a ≠ 0 ∧ (occurrences a b d).card < 11

/-- Bound the chance that a fixed bit has a deficient count. -/
lemma tail (q : Fintype.card F = 2^18) (b : ZMod 2) :
    (U (Diag → F)).E (fun d => flag (off b d)) < 444/1000 := by
  refine lt_of_le_of_lt (union univ (off b)
    (fun a d => a ≠ 0 ∧ (occurrences a b d).card < 11)
    (fun _ ⟨a,h⟩ => ⟨a,mem_univ _,h⟩) (z:=30495547996*(1/2)^54) ?_) ?_
  · intro a _
    by_cases h : a = 0
    · simp only [h,ne_eq,not_true_eq_false,false_and,no not_false,Draw.const]
      norm_num
    · simp only [and_iff_right h]
      exact rare h b
  · norm_num [q]

/-- Choose one diagonal giving at least eleven copies of each bit for every nonzero multiplier. -/
theorem balanced (q : Fintype.card F = 2^18) :
    ∃ d : Diag → F, ∀ a : F, a ≠ 0 → ∀ b, 11 ≤ (occurrences a b d).card := by
  obtain ⟨d,x,y⟩ := avoid_both _ _ ((add_lt_add (tail q 0) (tail q 1)).trans (by norm_num))
  refine ⟨d,fun a ha b => le_of_not_gt fun e => ?_⟩
  rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) b with rfl|rfl
  · exact x ⟨a,ha,e⟩
  · exact y ⟨a,ha,e⟩

end

/-! The binary pairing induced by a symmetric field pairing (sec:packed). -/
open Module Connes.Dinur Connes.Dinur.BridgePath

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]
local notation "U" => Draw.uniform
open Connes.Dinur.BridgeFourier (phase phase_zero phase_one phase_sum
  phase_sub bsign exists_coordinate)

variable [CharP F 2]

section

/-- Primal coordinates for the two seed registers and their field characters. -/
structure Pairing (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  form : V ≃ₗ[F] Dual F V
  swap : ∀ x y, form x y = form y x

namespace Pairing

/-- Use the coordinate pairing from a specified field basis. -/
def ofBasis {I : Type} [Finite I] (b : Basis I F V) : Pairing F V where
  form := b.toDualEquiv
  swap x y := by
    change b.toDual x y = b.toDual.flip x y
    have h : b.toDual = b.toDual.flip := by
      apply b.ext
      intro i
      apply b.ext
      intro j
      rw [LinearMap.flip_apply,b.toDual_apply,b.toDual_apply]
      simp only [@eq_comm I i j]
    exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

variable (P : Pairing F V)
omit [Fintype F] [Fintype V]

/-- Extract a binary pairing from the symmetric field form. -/
def twist : Twist V where
  bit x y := bit (digit (P.form x y))
  left z x y := by simp only [map_add,LinearMap.add_apply,digit,bit_add]
  right x y z := by simp only [map_add,digit,bit_add]

/-- The binary pairing inherits symmetry. -/
lemma symmetric (a b : V) : P.twist.bit a b = P.twist.bit b a := by
  simp only [twist,P.swap a b]

/-- The binary pairing separates distinct first arguments. -/
lemma injective : Function.Injective P.twist.bit := by
  intro x y h
  by_contra hn
  have k : P.form (x-y) ≠ 0 := fun e => hn (sub_eq_zero.mp
    (P.form.injective (e.trans (map_zero P.form).symm)))
  obtain ⟨v,hv⟩ := onto k 1
  have g : P.twist.bit (x-y) v = true := by
    simp only [twist,digit,hv,(exists_coordinate F).choose_spec]
    decide
  have a := bit_inj (congrFun h v)
  change digit (P.form x v) = digit (P.form y v) at a
  simp only [twist,map_sub,LinearMap.sub_apply,digit] at g a
  simp [a,bit] at g

/-- The sign of the binary pairing equals the field phase. -/
lemma value (u v : V) : (if P.twist.bit u v then (-1:ℝ) else 1) = phase (P.form u v) := by
  simp only [twist,bit,decide_eq_true_eq,phase,digit,bsign]
  rw [ite_not]

end Pairing

end

/-! Field-linear restriction and the fixed twist character (sec:packed). -/
variable (P : Pairing F V)

/-- Pull back a full field character to the parameter space. -/
def Pairing.pull (L : V →ₗ[F] V) : V →ₗ[F] V :=
  P.form.symm.toLinearMap.comp (L.dualMap.comp P.form.toLinearMap)

omit [Fintype V] [Fintype F] in
/-- Move a linear map through the binary pairing by its dual map. -/
lemma Pairing.pulled (L : V →ₗ[F] V) (a b : V) :
    P.twist.bit (P.pull L a) b = P.twist.bit a (L b) := by
  simp only [twist,pull,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.dualMap_apply]

omit [Fintype F] [Fintype V] in
/-- The binary pairing is additive in its first argument. -/
lemma Pairing.addL (a b c : V) : P.twist.bit (a+b) c =
    (P.twist.bit a c ^^ P.twist.bit b c) := P.twist.left c a b

/-- A parametrized subspace for a row-three prompt. -/
structure Plane where
  u : V →ₗ[F] V
  w : V →ₗ[F] V
  symmetry : ∀ x y, P.form (u x) (w y) = P.form (u y) (w x)

namespace Plane
variable {P} (S : Plane P)

/-- Combine the two pulled-back linear maps of a plane. -/
def joint : V × V →ₗ[F] V :=
  (P.pull S.u).coprod (P.pull S.w)

omit [Fintype F] [Fintype V] in
/-- Evaluate the combined pullback against a sampled argument. -/
lemma combined (x y s : V) : P.twist.bit (S.joint (x,y)) s =
    (P.twist.bit x (S.u s) ^^ P.twist.bit y (S.w s)) := by
  rw [joint,LinearMap.coprod_apply,P.addL,P.pulled,P.pulled]

/-- Binary pairing of the two coordinates of a plane point. -/
def diagonal (x : V) := P.twist.bit (S.u x) (S.w x)

omit [Fintype F] [Fintype V] in
/-- The cross terms in the diagonal expression match by plane symmetry. -/
lemma compatible (x y : V) : P.twist.bit (S.u x) (S.w y) =
    P.twist.bit (S.u y) (S.w x) := by
  simp only [Pairing.twist,S.symmetry x y]

omit [Fintype F] [Fintype V] in
/-- The diagonal pairing is an additive parity. -/
lemma character : Parity S.diagonal := by
  intro x y
  rw [diagonal,diagonal,diagonal,map_add,map_add,P.addL,
    P.twist.right,P.twist.right,S.compatible x y]
  exact (by decide : ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c)) _ _ _

/-- The column-three constant. Its coordinates need no circuit cells. -/
def offset := (P.twist.complete P.symmetric P.injective S.character).choose

omit [Fintype F] in
/-- Evaluate the parity represented by the chosen offset. -/
lemma offset_bit (s : V) :
    P.twist.bit S.offset s = P.twist.bit (S.u s) (S.w s) :=
  congrFun (P.twist.complete P.symmetric P.injective S.character).choose_spec s

end Plane

end MIPStar.GapFormal.ScalePrice.Incidence
