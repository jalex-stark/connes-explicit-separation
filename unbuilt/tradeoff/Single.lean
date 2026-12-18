import scratch.connes.DoubleInner
import scratch.connes.DoubleComplete
import scratch.connes.DoubleSound
import scratch.connes.NineTable

/-! Generic 1-layer Mermin–Peres routing for any 4 × 4-answer `Weft.Play n m`.
Compresses questions by ~4× using a single Mermin–Peres square across `QA × QB`
questions (16 × 16 answers), paying only ONE `Double.Lift` and restoring
high-degree row copies via existing `Col 0` and `Col 1` with zero mirror slots. -/
namespace MIPStar.Connes.Tradeoff.Single
open Square Matrix AltPort Finset Crown Amplify
open Win (sign colsign)
open Duo (edge)
open Mux (Meter adapt adapt_corr coarse_sq)
open Nine (twice both read_pull)
open Double (bitA bitB cut other pair pairB join Lift lift_exists)

abbrev Reply := I × I
abbrev SlotA (QA : ℕ) := Fin QA × I
abbrev SlotB (QB : ℕ) := Fin QB × I

/-- Routing plan placing an `n × m` payload into a `QA × QB` single-square game. -/
structure Plan (QA QB n m : ℕ) where
  rA : Fin QA → J
  cB : Fin QB → J
  repA : J → Fin QA
  repB : J → Fin QB
  left : SlotA QA → Option (Fin n)
  right : SlotB QB → Option (Fin m)
  x : Fin n → SlotA QA
  y : Fin m → SlotB QB
  pass : Fin n → Fin m → SlotA QA
  tag0 : Fin n → Fin m
  tag1 : Fin n → Fin m

namespace Plan
variable {QA QB n m : ℕ} (p : Plan QA QB n m) (c : Weft.Play n m)

/-- Two single-square slots are compatible iff their Mermin–Peres outcomes match. -/
def compat (u : SlotA QA) (v : SlotB QB) : Prop :=
  edge (p.rA u.1, u.2) (p.cB v.1, v.2)

instance (u : SlotA QA) (v : SlotB QB) : Decidable (p.compat u v) := by
  unfold compat; infer_instance

/-- Payload predicate at a slot pair. -/
def board (u : SlotA QA) (v : SlotB QB) (a b : I) : Bool :=
  match p.left u, p.right v with
  | some i, some j => c.check i j a b
  | _, _ => true

/-- Full single-layer game predicate on `(Fin QA, Fin QB, I × I, I × I)`. -/
def check (x : Fin QA) (y : Fin QB) (a b : Reply) : Bool :=
  decide (sign a.1 (p.cB y) = colsign b.1 (p.cB y) (p.rA x)) &&
    p.board c (x, a.1) (y, b.1) a.2 b.2

/-- Coverage of old test `(i, j)`: either handled by main slot `p.x i`, or by a copy
whose two bits are both checked against existing columns `tag0 i` and `tag1 i`. -/
def covered (i : Fin n) (j : Fin m) : Prop :=
  let u := p.pass i j
  p.left u = some i ∧ p.compat u (p.y j) ∧
    (u = p.x i ∨
      (p.compat (p.x i) (p.y (p.tag0 i)) ∧ p.compat u (p.y (p.tag0 i)) ∧
       p.compat (p.x i) (p.y (p.tag1 i)) ∧ p.compat u (p.y (p.tag1 i)) ∧
       (∀ a b, c.check i (p.tag0 i) a b = true → bitA 0 a = bitA 0 b) ∧
       (∀ a b, c.check i (p.tag1 i) a b = true → bitA 1 a = bitA 0 b)))

instance (i : Fin n) (j : Fin m) : Decidable (p.covered c i j) := by
  unfold covered; dsimp only; infer_instance

structure Valid : Prop where
  repA_ok : ∀ i : J, p.rA (p.repA i) = i
  repB_ok : ∀ j : J, p.cB (p.repB j) = j
  first : ∀ i, p.left (p.x i) = some i
  last : ∀ j, p.right (p.y j) = some j
  all : ∀ i, ∀ j ∈ c.choices i, p.covered c i j

theorem validate
    (hA : ∀ i : J, p.rA (p.repA i) = i)
    (hB : ∀ j : J, p.cB (p.repB j) = j)
    (hf : ∀ i, p.left (p.x i) = some i)
    (hl : ∀ j, p.right (p.y j) = some j)
    (ha : ∀ i, (c.choices i).all (fun j => decide (p.covered c i j)) = true) :
    p.Valid c :=
  ⟨hA, hB, hf, hl, fun i j hj => of_decide_eq_true ((List.all_eq_true.mp (ha i)) j hj)⟩

/-- Uniform-weight `Game` on `Fin QA × Fin QB` with answers in `I × I`. -/
noncomputable def played : Game (Fin QA) (Fin QB) Reply Reply where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V := p.check c

theorem played_total : (p.played c).total = (QA : ℝ) * (QB : ℝ) := by
  simp [Game.total, played]

/-- Executable `CGame` with `QA × QB` uniform weights and `16 × 16` answers. -/
def predicate (x : Fin QA) (y : Fin QB) (a b : Fin 16) : Bool :=
  p.check c x y (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

def cgame : CGame := table (fun _ _ => 1) (p.predicate c)

theorem cgame_count : (p.cgame c).weights.length = QA * QB := table_size _ _

theorem cgame_weight (x : Fin QA) (y : Fin QB) : (p.cgame c).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (p.predicate c)).weight x y : ℝ) = _
  rw [table_weight, Nat.cast_one]

theorem cgame_total : (p.cgame c).toGame.total = (p.played c).total := by
  rw [played_total]
  change (∑ x : Fin QA, ∑ y : Fin QB, (p.cgame c).toGame.w x y) = _
  simp only [cgame_weight]
  simp

noncomputable def labels : Labels (p.played c) (p.cgame c).toGame where
  x := Equiv.refl _
  y := Equiv.refl _
  a := finProdFinEquiv
  b := finProdFinEquiv
  law x y := by rw [Game.μ, Game.μ, cgame_total, cgame_weight]; rfl
  accept x y u v := by
    change (table (fun _ _ => 1) (p.predicate c)).toGame.V x y
      (finProdFinEquiv u) (finProdFinEquiv v) = _
    rw [table_accept]
    simp [predicate, played]

end Plan

/-! ### Completeness (`coValue = 1`) -/
section Complete
variable {QA QB n m : ℕ} [NeZero n] [NeZero m] (p : Plan QA QB n m) (c : Weft.Play n m)

noncomputable def payloadStrat {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (S : CoStrategy (Fin n) (Fin m ⊕ Fin n) I I H) :
    CoStrategy (SlotA QA) (SlotB QB) I I H :=
  Double.pull S (fun u => (p.left u).getD 0) (fun v => .inl ((p.right v).getD 0))

set_option maxHeartbeats 600000 in
attribute [local irreducible] Nine.outer in
theorem perfect_strat {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j)
    (h : Double.Good c) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (S : CoStrategy (Fin QA) (Fin QB) Reply Reply E),
      ∀ x y a b, p.check c x y a b = false → S.corr x y a b = 0 := by
  obtain ⟨E, _, _, _, S, hS⟩ := h
  let R := Nine.outer j hj
  refine ⟨_, _, _, _, adapt (Double.pull R p.rA p.cB) (payloadStrat p S), ?_⟩
  rintro x y ⟨a, u⟩ ⟨b, v⟩ bad
  rw [adapt_corr]
  change R.corr (p.rA x) (p.cB y) a b *
    S.corr ((p.left (x, a)).getD 0) (.inl ((p.right (y, b)).getD 0)) u v = 0
  by_cases e : sign a (p.cB y) = colsign b (p.cB y) (p.rA x)
  · simp only [Plan.check, e, decide_true, Bool.true_and, Plan.board] at bad
    cases t : p.left (x, a) <;> cases z : p.right (y, b) <;> simp only [t, z] at bad
    · contradiction
    · contradiction
    · contradiction
    · rw [Option.getD_some, Option.getD_some,
        hS _ _ _ _ (by simpa [Double.Plan.verify] using bad), mul_zero]
  · have l := Nine.outer_ok hj hc (p.rA x) (p.cB y) a b e
    change R.corr _ _ _ _ = 0 at l
    rw [l, zero_mul]

theorem coValue_one [NeZero QA] [NeZero QB] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j) (h : Double.Good c) :
    (p.cgame c).coValue = 1 := by
  change (p.cgame c).toGame.coValue = 1
  obtain ⟨E, _, _, _, S, hS⟩ := perfect_strat p c hj hc h
  have hpos : 0 < (p.cgame c).toGame.total := by
    rw [p.cgame_total, p.played_total]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos QA)) (Nat.cast_pos.mpr (NeZero.pos QB))
  apply Nine.regroup S (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv) _ hpos.ne'
  intro x y u v bad
  apply hS x y u v
  change (table (fun _ _ => 1) (p.predicate c)).toGame.V x y
    (finProdFinEquiv u) (finProdFinEquiv v) = false at bad
  rw [table_accept] at bad
  simpa [Plan.predicate] using bad

end Complete

/-! ### Soundness (`qValue ≤ 1 - tiny (2 * (r + b + 37) + w)`) -/
noncomputable section Sound
variable {QA QB n m d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Plan QA QB n m} {c : Weft.Play n m}

/-- Decoded measurements with rectangle bound `δ` on every question pair. -/
structure Raw (p : Plan QA QB n m) (c : Weft.Play n m) (T : Rect d k) (δ : ℝ) where
  P : Fin QA → Meter Reply d
  Q : Fin QB → Meter Reply k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : Fin QA) (y : Fin QB) (f : Reply → A) (g : Reply → B) (u : A) (v : B),
    (∀ a b, f a = u → g b = v → p.check c x y a b = false) →
    size (((P x).post f).P u * T * ((Q y).post g).P v) ≤ δ

theorem miss_bound {r w : ℕ} {corr : Corr (Fin QA) (Fin QB) Reply Reply}
    (hQA : 0 < QA) (hQB : 0 < QB) (hw : QA * QB ≤ 2 ^ w)
    (hc : corr.IsProb) (hs : 1 - (p.played c).winProb corr ≤ tiny (r * 2 + w))
    (x : Fin QA) (y : Fin QB) :
    Square.missProb (p.played c) corr x y ≤ (2 : ℝ) ^ w * tiny (r * 2 + w) := by
  have hp : 0 < (p.played c).total := by
    rw [p.played_total]; positivity
  have h := Square.at_le (fun i j => mul_nonneg ((p.played c).μ_nonneg i j)
    (Square.miss_nonneg (G := p.played c) hc i j)) x y
  rw [Square.all_misses hp.ne' hc, Game.μ, show (p.played c).w x y = 1 from rfl,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm, p.played_total]
  have hle : (QA : ℝ) * (QB : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hw
  exact mul_le_mul hle hs (sub_nonneg.mpr ((p.played c).winProb_le_one hc)) (by positivity)

theorem decode {r w : ℕ} {P : Fin QA → Meter Reply d} {Q : Fin QB → Meter Reply k}
    {corr : Corr (Fin QA) (Fin QB) Reply Reply}
    (hQA : 0 < QA) (hQB : 0 < QB) (hw : QA * QB ≤ 2 ^ w)
    (hc : corr.IsProb) (hs : 1 - (p.played c).winProb corr ≤ tiny (r * 2 + w))
    (hr : ∀ x y u v, size ((P x).P u * T * (Q y).P v) ^ 2 = corr x y u v) :
    Nonempty (Raw p c T (tiny r)) := by
  refine ⟨⟨P, Q, (tiny_pos _).le, ?_⟩⟩
  intro A B _ _ _ _ x y f g u v h
  apply Square.to_amplitude (w := w) (rectHSNorm_nonneg _ _)
  rw [coarse_sq]
  apply le_trans _ (miss_bound hQA hQB hw hc hs x y)
  refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
  rw [hr]
  split
  · rename_i t
    have e : (p.played c).V x y a b = false := h _ _ t.1 t.2
    rw [e, if_neg (by decide)]
  · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)

namespace Raw
variable (s : Raw p c T δ) (v : p.Valid c)

/-- The three row/column representatives form a Mermin–Peres `Magic T (32 * δ)`. -/
def magic : Square.Magic T (32 * δ) where
  p i := (s.P (p.repA i)).obs Prod.fst
  q j := (s.Q (p.repB j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) s.pos
  test i j a b h := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply s.hit (p.repA i) (p.repB j) Prod.fst Prod.fst a b
    intro u w hu hw
    simp [Plan.check, v.repA_ok, v.repB_ok, hu, hw, h]

theorem link (x : Fin QA) (y : Fin QB) (b : Bool) :
    Square.Close (2 * δ) ((cut (s.P x) (bitA (p.cB y))).P b * T)
      (T * (cut (s.Q y) (bitB (p.cB y) (p.rA x))).P b) := by
  let f := bitA (p.cB y)
  let g := bitB (p.cB y) (p.rA x)
  have m (i j : Bool) (e : i ≠ j) :
      size ((cut (s.P x) f).P i * T * (cut (s.Q y) g).P j) ≤ δ := by
    rw [cut, cut, twice, twice]
    apply s.hit x y
    intro a t ha ht
    have l : sign a.1 (p.cB y) ≠ colsign t.1 (p.cB y) (p.rA x) := fun l =>
      e (ha.symm.trans (l.trans ht))
    simp [Plan.check, l]
  have h1 := m b (!b) (by cases b <;> decide)
  have h2 := m (!b) b (by cases b <;> decide)
  rw [other] at h1 h2
  exact Nine.two_blocks h1 h2

def mirrorR (i : J) (a : I) :=
  (cut (s.Q (p.repB 0)) (bitB 0 i)).P (bitA 0 a) *
    (cut (s.Q (p.repB 1)) (bitB 1 i)).P (bitA 1 a)

def mirrorL (j : J) (b : I) :=
  (cut (s.P (p.repA 0)) (bitA j)).P (bitB j 0 b) *
    (cut (s.P (p.repA 1)) (bitA j)).P (bitB j 1 b)

include v in
theorem first (x : Fin QA) (a : I) :
    Square.Close (4 * δ) (((s.P x).post Prod.fst).P a * T) (T * s.mirrorR (p.rA x) a) := by
  have h := s.link x (p.repB 0) (bitA 0 a)
  have k := s.link x (p.repB 1) (bitA 1 a)
  rw [v.repB_ok] at h k
  rw [mirrorR, ← pair]
  exact (join (Meter.proj _ _) (Meter.proj _ _) h k).mono (by linarith)

include v in
theorem last (y : Fin QB) (b : I) :
    Square.Close (4 * δ) (s.mirrorL (p.cB y) b * T) (T * ((s.Q y).post Prod.fst).P b) := by
  have h := s.link (p.repA 0) y (bitB (p.cB y) 0 b)
  have k := s.link (p.repA 1) y (bitB (p.cB y) 1 b)
  rw [v.repA_ok] at h k
  rw [mirrorL, ← pairB _ (p.cB y)]
  exact (join (Meter.proj _ _) (Meter.proj _ _) h k).mono (by linarith)

theorem replace (x : Fin QA) (y : Fin QB) (a b : I) :
    Square.Close (16 * δ)
      (((s.magic v).p (p.rA x)).P a * T * ((s.magic v).q (p.cB y)).P b)
      (((s.P x).post Prod.fst).P a * T * ((s.Q y).post Prod.fst).P b) := by
  have l := s.first v (p.repA (p.rA x)) a
  have t := s.last v (p.repB (p.cB y)) b
  rw [v.repA_ok] at l
  rw [v.repB_ok] at t
  have hA := (l.trans (s.first v x a).symm).rproj (((s.Q (p.repB (p.cB y))).post Prod.fst).proj b)
  have hB := (t.symm.trans (s.last v y b)).lproj (((s.P x).post Prod.fst).proj a)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hB
  exact (hA.trans hB).mono (by linarith)

theorem preimage {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : Fin QA) (y : Fin QB) (a b : I) (f : I → A) (g : I → B) (u : A) (v' : B)
    (z : ∀ i l, f i = u → g l = v' → p.board c (x, a) (y, b) i l = false) :
    size (((s.P x).post (f ∘ Prod.snd)).P u *
      (((s.P x).post Prod.fst).P a * T * ((s.Q y).post Prod.fst).P b) *
      ((s.Q y).post (g ∘ Prod.snd)).P v') ≤ δ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (((s.Q y).post _).P v'), both, both]
  apply s.hit x y
  rintro ⟨i, r⟩ ⟨l, t⟩ k h
  simp only [Prod.mk.injEq, Function.comp_apply] at k h
  obtain ⟨kr, rfl⟩ := k
  obtain ⟨rfl, ht⟩ := h
  simp only [Plan.check, z _ _ kr ht, Bool.and_false]

end Raw

/-- Delivered payload measurements on a single normalized state after ONE `Double.Lift`. -/
structure Delivered (p : Plan QA QB n m) (c : Weft.Play n m) (T : Rect d k) (ρ : ℝ) where
  P : SlotA QA → Meter I d
  Q : SlotB QB → Meter I k
  pos : 0 ≤ ρ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u : SlotA QA) (v : SlotB QB), p.compat u v →
    ∀ (f : I → A) (g : I → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → p.board c u v i j = false) →
    size (((P u).post f).P a * T * ((Q v).post g).P b) ≤ ρ

def Raw.deliver (s : Raw p c T δ) (v : p.Valid c) (l : Lift (s.magic v)) :
    Delivered p c l.state (29542 * δ) where
  P u := l.left (p.rA u.1, u.2) ((s.P u.1).post Prod.snd)
  Q w := l.right (p.cB w.1, w.2) ((s.Q w.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) s.pos
  hit := by
    intro A B _ _ _ _ u w h f g a b z
    rw [Lift.left, Lift.right, read_pull, read_pull]
    apply le_trans _ (show 920 * (32 * δ) + 6 * (17 * δ) ≤ 29542 * δ by linarith)
    apply l.send (p.rA u.1, u.2) (p.cB w.1, w.2) h _ _ a b (mul_nonneg (by norm_num) s.pos)
    rw [twice, twice]
    have t := (((s.replace v u.1 w.1 u.2 w.2).lproj
      (((s.P u.1).post (f ∘ Prod.snd)).proj a)).rproj
        (((s.Q w.1).post (g ∘ Prod.snd)).proj b)).bound
    apply t.trans
    have m := s.preimage u.1 w.1 u.2 w.2 f g a b z
    linarith only [m]

namespace Delivered
variable {ρ : ℝ} (s : Delivered p c T ρ)

theorem bit_agree {u : SlotA QA} {w : SlotB QB} {i : Fin n} {j : Fin m}
    (h : p.compat u w) (hu : p.left u = some i) (hw : p.right w = some j)
    (f g : I → Bool) (hf : ∀ a b, c.check i j a b = true → f a = g b) (b : Bool) :
    Square.Close (2 * ρ) (((s.P u).post f).P b * T) (T * ((s.Q w).post g).P b) := by
  have m (x y : Bool) (e : x ≠ y) :
      size (((s.P u).post f).P x * T * ((s.Q w).post g).P y) ≤ ρ := by
    apply s.hit u w h f g x y
    intro a t ha ht
    apply Bool.eq_false_iff.mpr
    intro ok
    simp only [Plan.board, hu, hw] at ok
    exact e (ha.symm.trans ((hf a t ok).trans ht))
  have h1 := m b (!b) (by cases b <;> decide)
  have h2 := m (!b) b (by cases b <;> decide)
  have oth (P : Meter Bool d) (x : Bool) : P.P (!x) = 1 - P.P x := by
    rw [eq_sub_iff_add_eq]
    cases x <;> simpa [Fintype.sum_bool, add_comm] using P.ok.total
  have oth' (Q : Meter Bool k) (x : Bool) : Q.P (!x) = 1 - Q.P x := by
    rw [eq_sub_iff_add_eq]
    cases x <;> simpa [Fintype.sum_bool, add_comm] using Q.ok.total
  rw [oth'] at h1
  rw [oth] at h2
  exact Nine.two_blocks h1 h2

theorem pair_id (P : Meter I d) (a : I) :
    (P.post (bitA 0)).P (bitA 0 a) * (P.post (bitA 1)).P (bitA 1 a) = (P.post id).P a := by
  have hid : (P.post id).P a = P.P a := by simp [Meter.post, Meter.bunch]
  rw [hid]
  change P.bunch (bitA 0) _ * P.bunch (bitA 1) _ = P.P a
  apply P.ext
  intro t
  rw [Matrix.mul_assoc, Meter.bunch_mul]
  by_cases h : t = a
  · rw [h, if_pos rfl, Meter.bunch_mul, if_pos rfl, P.ok.idem]
  rw [P.ok.orth _ _ (Ne.symm h)]
  split
  · rename_i e
    rw [Meter.bunch_mul, if_neg]
    intro f
    exact h ((by decide : ∀ x y : I, bitA 0 x = bitA 0 y → bitA 1 x = bitA 1 y → x = y) t a f e)
  rw [Matrix.mul_zero]

theorem restore_copy (v : p.Valid c) (i : Fin n) (j : Fin m) (hj : j ∈ c.choices i) (a : I) :
    Square.Close (8 * ρ) (((s.P (p.x i)).post id).P a * T)
      (((s.P (p.pass i j)).post id).P a * T) := by
  obtain ⟨hu, _, eq | ⟨c0m, c0u, c1m, c1u, f0, f1⟩⟩ := v.all i j hj
  · rw [eq]
    exact (Square.Close.refl _).mono (by linarith only [s.pos])
  have m0 := s.bit_agree c0m (v.first i) (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 (bitA 0 a)
  have m1 := s.bit_agree c1m (v.first i) (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 (bitA 1 a)
  have u0 := s.bit_agree c0u hu (v.last (p.tag0 i)) (bitA 0) (bitA 0) f0 (bitA 0 a)
  have u1 := s.bit_agree c1u hu (v.last (p.tag1 i)) (bitA 1) (bitA 0) f1 (bitA 1 a)
  have jm := join (Meter.proj _ _) (Meter.proj _ _) m0 m1
  have ju := join (Meter.proj _ _) (Meter.proj _ _) u0 u1
  rw [pair_id] at jm ju
  exact (jm.trans ju.symm).mono (by linarith)

def trial (v : p.Valid c) : Weft.Trial c T (288 * ρ) where
  P i := (s.P (p.x i)).obs id
  Q j := (s.Q (p.y j)).obs id
  pos := mul_nonneg (by norm_num) s.pos
  test i j hj a b bad := by
    obtain ⟨hu, hc, _⟩ := v.all i j hj
    have m := s.hit _ _ hc id id a b (by
      intro u w h1 h2
      change u = a at h1
      change w = b at h2
      simp [Plan.board, hu, v.last, h1, h2, bad])
    have f := ((s.restore_copy v i j hj a).rproj (((s.Q (p.y j)).post id).proj b)).bound
    apply (mul_le_mul_of_nonneg_left f (show (0 : ℝ) ≤ 32 by norm_num)).trans
    linarith only [m]

end Delivered

def budget (r b : ℕ) := r + (b + 37)
def bits (r b w : ℕ) := (budget r b) * 2 + w

theorem extract {r b : ℕ} (s : Raw p c T (tiny (budget r b))) (ht : size T = 1)
    (v : p.Valid c) (f : Weft.Forces c b) : Witness (tiny r) := by
  have h : 2 ^ 24 * tiny (budget r b) ≤ tiny (r + (b + 13)) := tiny_mul (by unfold budget; omega)
  have q := h.trans (tiny_one _)
  obtain ⟨l⟩ := lift_exists (s.magic v) ht (by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans q)
  apply f ((s.deliver v l).trial v) l.norm
  simp only [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (by norm_num) (tiny_pos _).le).trans h

theorem qValue_bound [NeZero QA] [NeZero QB] {r b w : ℕ}
    (hw : QA * QB ≤ 2 ^ w) (v : p.Valid c)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    (p.cgame c).qValue ≤ 1 - tiny (bits r b w) := by
  change (p.cgame c).toGame.qValue ≤ _
  rw [← (p.labels c).q_eq]
  apply (p.played c).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d, k, _, _, T, P, Q, ht, hp, hq, hr⟩ := Mux.asymmetric S
  let P' : Fin QA → Meter Reply d := fun x => ⟨P x, hp x⟩
  let Q' : Fin QB → Meter Reply k := fun y => ⟨Q y, hq y⟩
  obtain ⟨s⟩ := decode (p := p) (c := c) (T := T) (P := P') (Q := Q')
    (r := budget r b) (w := w) (NeZero.pos QA) (NeZero.pos QB) hw
    S.corr_isProb (sub_le_comm.mp e.le) hr
  exact h (extract s ht v f)

/-- Closed separation record for a `QA × QB`, `16 × 16` single-square game. -/
structure Result (G : CGame) (QA QB b : ℕ) : Prop where
  valid : G.IsValid
  nX : G.nX = QA
  nY : G.nY = QB
  nA : G.nA = 16
  nB : G.nB = 16
  weights : G.weights.length = QA * QB
  co : G.coValue = 1
  q : G.qValue ≤ 1 - tiny b
  strict : G.qValue < 1

theorem close [NeZero QA] [NeZero QB] [NeZero n] [NeZero m] {r b w : ℕ}
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j)
    (hg : Double.Good c) (hw : QA * QB ≤ 2 ^ w) (v : p.Valid c)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) :
    Result (p.cgame c) QA QB (bits r b w) := by
  have hco := coValue_one p c hj hc hg
  have hq := qValue_bound hw v f h
  refine ⟨?_, rfl, rfl, rfl, rfl, p.cgame_count c, hco, hq,
    hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms coValue_one
#print axioms qValue_bound
#print axioms close
end Sound
end MIPStar.Connes.Tradeoff.Single
