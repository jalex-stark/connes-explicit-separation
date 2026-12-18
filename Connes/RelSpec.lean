module

public import Connes.RelOrbit

@[expose] public section
/-! A group-theoretic statement of the precise normalization input.

GYZ arXiv:2610.10248v2, 03-kazhdan-compressor-pair-rezhi.tex lines 103–246.
For each ordered triple (i,j,k) of distinct roots use (A,B,C) = (Xij,Xjk,Xik).
For C the three compatible outer roots in E4 are A, B, C. The mixed action
on C uses precisely A and B as the two factors. -/
namespace MIPStar.ConnesRel
open ConnesCircuit

/-- The labels 0, 1, 2, 3, -1, -2, -3 in this order. -/
inductive L where
  | z | u | v | w | m | n | p
  deriving DecidableEq

/-- Root pairs in lexicographic order. -/
inductive Pair where
  | r12 | r13 | r21 | r23 | r31 | r32

/-- The map m ↦ -m on coefficient indices. -/
def opp : L → L
  | .z => .z
  | .u => .m
  | .v => .n
  | .w => .p
  | .m => .u
  | .n => .v
  | .p => .w

/-- Index a of a shear s_ab, as a positive coefficient label. -/
def dest : Pair → L
  | .r12 | .r13 => .u
  | .r21 | .r23 => .v
  | .r31 | .r32 => .w

/-- Index b of a shear s_ab, as a positive coefficient label. -/
def src : Pair → L
  | .r21 | .r31 => .u
  | .r12 | .r32 => .v
  | .r13 | .r23 => .w

variable {G : Type*} [Group G]

/-- Use both conjugating signs. True denotes the inverse. -/
def signed (s : G) (rev : Bool) := if rev then s⁻¹ else s

/-- GYZ action-zero through action-mixed. The commutator reads A first. -/
def rhs (A B C : L → G) (r : Pair) (rev : Bool) (i : L) : G :=
  if i = src r then cm (A i) (B (if rev then opp (dest r) else dest r))
  else if i = opp (src r) then cm (A i) (B (if rev then dest r else opp (dest r)))
  else C i

/-- The two roots of the fourth-power relation, squared instead for recovery. -/
def twist (a b : G) := (a * b⁻¹ * a)^2

/-- GYZ root relations, both shear actions and negative recovery for one orientation. -/
structure Piece (A B C : L → G) (s : Pair → G) : Prop where
  e0 : ∀ i, A i ^ 5 = 1
  e1a : ∀ i k, cm (A i) (A k) = 1
  e1b : ∀ i k, cm (A i) (C k) = 1
  e1c : ∀ i k, cm (B i) (C k) = 1
  e2 : ∀ i, cm (A i) (B .z) = C i
  e3 : ∀ i, cm (A .z) (B i) = C i
  e4a : ∀ i k t, cm (cm (A i) (B k)) (A t) = 1
  e4b : ∀ i k t, cm (cm (A i) (B k)) (B t) = 1
  e4c : ∀ i k t, cm (cm (A i) (B k)) (C t) = 1
  action : ∀ r rev i, MulAut.conj (signed (s r) rev) (C i) = rhs A B C r rev i
  nu : MulAut.conj (twist (s .r12) (s .r21)) (C .u) = C .m
  nv : MulAut.conj (twist (s .r23) (s .r32)) (C .v) = C .n
  nw : MulAut.conj (twist (s .r31) (s .r13)) (C .w) = C .p

/-- GYZ shear-comm and the following shear-root relation in one orientation.
Reversed commutations follow by symmetry, self-commutations hold in every group. -/
structure Shear (a b c : G) : Prop where
  ac : cm a c = 1
  bc : cm b c = 1
  ab : cm a b = c

/-- The presentation of Q as relations on 48 arbitrary target elements. -/
structure Presentation (x : Pair → L → G) (s : Pair → G) : Prop where
  p123 : Piece (x .r12) (x .r23) (x .r13) s
  p132 : Piece (x .r13) (x .r32) (x .r12) s
  p213 : Piece (x .r21) (x .r13) (x .r23) s
  p231 : Piece (x .r23) (x .r31) (x .r21) s
  p312 : Piece (x .r31) (x .r12) (x .r32) s
  p321 : Piece (x .r32) (x .r21) (x .r31) s
  s123 : Shear (s .r12) (s .r23) (s .r13)
  s132 : Shear (s .r13) (s .r32) (s .r12)
  s213 : Shear (s .r21) (s .r13) (s .r23)
  s231 : Shear (s .r23) (s .r31) (s .r21)
  s312 : Shear (s .r31) (s .r12) (s .r32)
  s321 : Shear (s .r32) (s .r21) (s .r31)
  torsion : (s .r12 * (s .r21)⁻¹ * s .r12)^4 = 1

/-- Centralizing all 24 named generators of H. -/
def Centralizes (x : Pair → L → G) (b : G) : Prop :=
  ∀ r, MulAut.conj b (x r .z) = x r .z ∧ MulAut.conj b (x r .u) = x r .u ∧
       MulAut.conj b (x r .v) = x r .v ∧ MulAut.conj b (x r .w) = x r .w

/-- One consequence of GYZ normalization (02-preliminaries-rezhi.tex lines 241–277).
A hypothesis on G, intended for unitaries in a tracial matrix ultraproduct. -/
def Normalization (G : Type*) [Group G] : Prop :=
  ∀ (x : Pair → L → G) (s : Pair → G) (b : G),
    Presentation x s → Centralizes x b →
    cm (x .r12 .v) (MulAut.conj (s .r12) b) = 1

/-- The shear and root relations transport under an automorphism fixing the shears. -/
theorem Piece.transport {A B C a b c : L → G} {s : Pair → G}
    (h : Piece A B C s) (f : MulAut G)
    (ha : ∀ i, f (A i) = a i) (hb : ∀ i, f (B i) = b i)
    (hc : ∀ i, f (C i) = c i) (hs : ∀ r, f (s r) = s r) :
    Piece a b c s := by
  refine ⟨fun i => trans_pow (ha i) (h.e0 i),
    fun i k => trans_com (ha i) (ha k) (h.e1a i k),
    fun i k => trans_com (ha i) (hc k) (h.e1b i k),
    fun i k => trans_com (hb i) (hc k) (h.e1c i k),
    fun i => trans_root (ha i) (hb .z) (hc i) (h.e2 i),
    fun i => trans_root (ha .z) (hb i) (hc i) (h.e3 i),
    fun i k t => trans_nest (ha i) (hb k) (ha t) (h.e4a i k t),
    fun i k t => trans_nest (ha i) (hb k) (hb t) (h.e4b i k t),
    fun i k t => trans_nest (ha i) (hb k) (hc t) (h.e4c i k t), ?_,
    trans_recover (hs .r12) (hs .r21) (hc .u) (hc .m) h.nu,
    trans_recover (hs .r23) (hs .r32) (hc .v) (hc .n) h.nv,
    trans_recover (hs .r31) (hs .r13) (hc .w) (hc .p) h.nw⟩
  intro r rev i
  have e := h.action r rev i
  simp only [MulAut.conj_apply, signed, rhs] at e ⊢
  simpa only [cm, apply_ite f, map_mul, map_inv, ha, hb, hc, hs] using congrArg f e

theorem viaRoot {a b c w : G} (e : cm a b = c) (h : cm c w = 1) :
    cm (cm a b) w = 1 := by rw [e]; exact h

theorem viaShear {a b c w t : G}
    (ha : MulAut.conj t c = cm a b) (hw : MulAut.conj t w = w) (h : cm c w = 1) :
    cm (cm a b) w = 1 := trans_com ha hw h

theorem viaSymm {a b u v w : G} (e : cm a b = cm u v) (h : cm (cm u v) w = 1) :
    cm (cm a b) w = 1 := by rw [e]; exact h

theorem viaBoth {a b c : G} (h : cm a c = 1) (k : cm b c = 1) :
    cm (cm a b) c = 1 := by
  have eq {x : G} (e : cm x c = 1) : MulAut.conj c x = x := by
    have hx : x * c = c * x := by
      have t := congrArg (fun z => z*c*x) e
      simpa only [cm, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, one_mul, mul_one] using t
    rw [MulAut.conj_apply, ← hx, mul_assoc, mul_inv_cancel, mul_one]
  have t : MulAut.conj c (cm a b) = cm a b := by
    unfold cm
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, eq h, eq k]
  have hx : c * cm a b = cm a b * c := by
    simpa only [MulAut.conj_apply, mul_assoc, inv_mul_cancel, mul_one]
      using congrArg (· * c) t
  rw [cm, ← hx, mul_assoc c, mul_inv_cancel, mul_one, mul_inv_cancel]

end MIPStar.ConnesRel
