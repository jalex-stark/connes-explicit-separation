import scratch.connes.DoubleInner
import scratch.connes.DoubleComplete
import scratch.connes.DoubleSound
import scratch.connes.BlockWing.Sound
import scratch.connes.Prism.Perfect

/-! Generic 1-layer Mermin–Peres routing for any 4 × 2-answer `Pack.Layout h w`
(such as `BlockWing.Span.smaller`, 49 × 61 with 4 × 2 answers), producing an
executable `CGame` on `QA × QB` questions with `16 × 8` answers (`I × I` and `I × K`).
Uses a single `Double.Lift` with zero duplicate copies (`29542 ≤ 2^15` bits overhead). -/
namespace MIPStar.Connes.Tradeoff.SingleRect
open Square Matrix AltPort Finset Crown Amplify Pack Prism BlockWing
open Win (sign colsign)
open Duo (edge)
open Mux (Meter adapt adapt_corr coarse_sq)
open Nine (twice both read_pull)
open Double (bitA bitB other join Lift lift_exists)

abbrev ReplyA := I × I
abbrev ReplyB := I × K
abbrev SlotA (QA : ℕ) := Fin QA × I
abbrev SlotB (QB : ℕ) := Fin QB × I

/-- Routing plan placing a `Pack.Layout h w` into a `QA × QB` single-square game (no copies). -/
structure Plan (QA QB h w : ℕ) where
  rA : Fin QA → J
  cB : Fin QB → J
  repA : J → Fin QA
  repB : J → Fin QB
  left : SlotA QA → Option (Fin h)
  right : SlotB QB → Option (Fin w)
  x : Fin h → SlotA QA
  y : Fin w → SlotB QB

namespace Plan
variable {QA QB h w : ℕ} (p : Plan QA QB h w) (s : Pack.Layout h w)

/-- Two single-square slots are compatible iff their Mermin–Peres outcomes match. -/
def compat (u : SlotA QA) (v : SlotB QB) : Prop :=
  edge (p.rA u.1, u.2) (p.cB v.1, v.2)

instance (u : SlotA QA) (v : SlotB QB) : Decidable (p.compat u v) := by
  unfold compat; infer_instance

/-- Payload predicate at a slot pair. -/
def board (u : SlotA QA) (v : SlotB QB) (a : I) (b : K) : Bool :=
  match p.left u, p.right v with
  | some i, some j => (Pack.sheet s).test i j a b
  | _, _ => true

/-- Full single-layer game predicate on `(Fin QA, Fin QB, I × I, I × K)`. -/
def check (x : Fin QA) (y : Fin QB) (a : ReplyA) (b : ReplyB) : Bool :=
  decide (sign a.1 (p.cB y) = colsign b.1 (p.cB y) (p.rA x)) &&
    p.board s (x, a.1) (y, b.1) a.2 b.2

structure Valid : Prop where
  repA_ok : ∀ i : J, p.rA (p.repA i) = i
  repB_ok : ∀ j : J, p.cB (p.repB j) = j
  first : ∀ i, p.left (p.x i) = some i
  last : ∀ j, p.right (p.y j) = some j
  all : ∀ xy ∈ (Pack.sheet s).pairs, p.compat (p.x xy.1) (p.y xy.2)

theorem validate
    (hA : ∀ i : J, p.rA (p.repA i) = i)
    (hB : ∀ j : J, p.cB (p.repB j) = j)
    (hf : ∀ i, p.left (p.x i) = some i)
    (hl : ∀ j, p.right (p.y j) = some j)
    (ha : (Pack.sheet s).pairs.all (fun xy => decide (p.compat (p.x xy.1) (p.y xy.2))) = true) :
    p.Valid s :=
  ⟨hA, hB, hf, hl, fun xy hxy => of_decide_eq_true ((List.all_eq_true.mp ha) xy hxy)⟩

/-- Uniform-weight `Game` on `Fin QA × Fin QB` with answers in `I × I` and `I × K`. -/
noncomputable def played : Game (Fin QA) (Fin QB) ReplyA ReplyB where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V := p.check s

theorem played_total : (p.played s).total = (QA : ℝ) * (QB : ℝ) := by
  simp [Game.total, played]

/-- Executable `CGame` with `QA × QB` uniform weights and `16 × 8` answers. -/
def predicate (x : Fin QA) (y : Fin QB) (a : Fin 16) (b : Fin 8) : Bool :=
  p.check s x y (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

def cgame : CGame := table (fun _ _ => 1) (p.predicate s)

theorem cgame_count : (p.cgame s).weights.length = QA * QB := table_size _ _

theorem cgame_weight (x : Fin QA) (y : Fin QB) : (p.cgame s).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (p.predicate s)).weight x y : ℝ) = _
  rw [table_weight, Nat.cast_one]

theorem cgame_total : (p.cgame s).toGame.total = (p.played s).total := by
  rw [played_total]
  change (∑ x : Fin QA, ∑ y : Fin QB, (p.cgame s).toGame.w x y) = _
  simp only [cgame_weight]
  simp

noncomputable def labels : Labels (p.played s) (p.cgame s).toGame where
  x := Equiv.refl _
  y := Equiv.refl _
  a := finProdFinEquiv
  b := finProdFinEquiv
  law x y := by rw [Game.μ, Game.μ, cgame_total, cgame_weight]; rfl
  accept x y u v := by
    change (table (fun _ _ => 1) (p.predicate s)).toGame.V x y
      (finProdFinEquiv u) (finProdFinEquiv v) = _
    rw [table_accept]
    simp [predicate, played]

end Plan

/-! ### Completeness (`coValue = 1`) -/
section Complete
open scoped InnerProductSpace

noncomputable def pullStrat {H X Y Z W A B : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype A] [Fintype B]
    (S : CoStrategy X Y A B H) (f : Z → X) (g : W → Y) : CoStrategy Z W A B H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice u := S.alice (f u)
  bob v := S.bob (g v)
  alice_pos _ _ := S.alice_pos _ _
  bob_pos _ _ := S.bob_pos _ _
  alice_sum _ := S.alice_sum _
  bob_sum _ := S.bob_sum _
  comm _ _ _ _ := S.comm _ _ _ _

theorem source_small_ok {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {h w : ℕ} {s : Pack.Layout h w} (L : Pack.Source s H) (g : Pack.paired s = true)
    (x : Fin h) (y : Fin w) (a : I) (b : K)
    (e : (Pack.sheet s).test x y a b = false) :
    L.small.corr x y a b = 0 := by
  change (⟪L.S.ψ, Pack.join L.S.alice x a (L.S.bob y b L.S.ψ)⟫_ℂ).re = 0
  have hc : Commute (Pack.join L.S.alice x a) (L.S.bob y b) :=
    Pack.join_comm (fun i k => L.S.comm i y k b) x a
  rw [Pack.apply_comm hc.eq, L.left_vec g, L.reject g x y a b e, inner_zero_right, Complex.zero_re]

variable {QA QB h w n m : ℕ} [NeZero h] [NeZero w] (p : Plan QA QB h w) (s : Pack.Layout h w)

set_option maxHeartbeats 600000 in
attribute [local irreducible] Nine.outer in
theorem perfect_strat {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j)
    {c : Board n m} {p0 : Wire.Plan n w} {o : Fin (h * 2) → Clip.Origin n m w}
    (solved : Sync.Solved c) (gp : Pack.paired s = true)
    (ha : Clip.honest c p0 s o = true) (hk : Wire.valid c p0 = true) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (S : CoStrategy (Fin QA) (Fin QB) ReplyA ReplyB E),
      ∀ x y a b, p.check s x y a b = false → S.corr x y a b = 0 := by
  obtain ⟨G', _, l, z, u, t, i, r, j', d⟩ := solved
  obtain ⟨Z⟩ := Pack.source ha hk t i r j' d
  let R := Nine.outer j hj
  let P := pullStrat Z.small (fun u => (p.left u).getD 0) (fun v => (p.right v).getD 0)
  refine ⟨_, _, _, _, adapt (pullStrat R p.rA p.cB) P, ?_⟩
  rintro x y ⟨a, u⟩ ⟨b, v⟩ bad
  rw [adapt_corr]
  change R.corr (p.rA x) (p.cB y) a b *
    Z.small.corr ((p.left (x, a)).getD 0) ((p.right (y, b)).getD 0) u v = 0
  by_cases e : sign a (p.cB y) = colsign b (p.cB y) (p.rA x)
  · simp only [Plan.check, e, decide_true, Bool.true_and, Plan.board] at bad
    cases tl : p.left (x, a) <;> cases tr : p.right (y, b) <;> simp only [tl, tr] at bad
    · contradiction
    · contradiction
    · contradiction
    · rw [Option.getD_some, Option.getD_some, source_small_ok Z gp _ _ _ _ bad, mul_zero]
  · have l0 := Nine.outer_ok hj hc (p.rA x) (p.cB y) a b e
    change R.corr _ _ _ _ = 0 at l0
    rw [l0, zero_mul]

theorem coValue_one [NeZero QA] [NeZero QB] {G : Type} [Group G] {j : G}
    (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j)
    {c : Board n m} {p0 : Wire.Plan n w} {o : Fin (h * 2) → Clip.Origin n m w}
    (solved : Sync.Solved c) (gp : Pack.paired s = true)
    (ha : Clip.honest c p0 s o = true) (hk : Wire.valid c p0 = true) :
    (p.cgame s).coValue = 1 := by
  change (p.cgame s).toGame.coValue = 1
  obtain ⟨E, _, _, _, S, hS⟩ := perfect_strat p s hj hc solved gp ha hk
  have hpos : 0 < (p.cgame s).toGame.total := by
    rw [p.cgame_total, p.played_total]
    exact mul_pos (Nat.cast_pos.mpr (NeZero.pos QA)) (Nat.cast_pos.mpr (NeZero.pos QB))
  apply Nine.regroup S (fun _ => finProdFinEquiv) (fun _ => finProdFinEquiv) _ hpos.ne'
  intro x y u v bad
  apply hS x y u v
  change (table (fun _ _ => 1) (p.predicate s)).toGame.V x y
    (finProdFinEquiv u) (finProdFinEquiv v) = false at bad
  rw [table_accept] at bad
  simpa [Plan.predicate] using bad

end Complete

/-! ### Soundness (`qValue ≤ 1 - tiny ((a + 15) * 2 + w)`) -/
noncomputable section Sound
variable {QA QB h w d k : ℕ} {T : Rect d k} {δ : ℝ} {p : Plan QA QB h w} {s : Pack.Layout h w}

def cut' {α : Type} [Fintype α] [DecidableEq α] (M : Meter (I × α) d) (f : I → Bool) :
    Meter Bool d :=
  (M.post Prod.fst).post f

theorem pair' {α : Type} [Fintype α] [DecidableEq α] (M : Meter (I × α) d) (i : I) :
    (cut' M (bitA 0)).P (bitA 0 i) * (cut' M (bitA 1)).P (bitA 1 i) =
      (M.post Prod.fst).P i := by
  let t := M.post Prod.fst
  change t.bunch (bitA 0) _ * t.bunch (bitA 1) _ = t.P i
  apply t.ext
  intro a
  rw [Matrix.mul_assoc, Meter.bunch_mul]
  by_cases h0 : a = i
  · rw [h0, if_pos rfl, Meter.bunch_mul, if_pos rfl, t.ok.idem]
  rw [t.ok.orth _ _ (Ne.symm h0)]
  split
  · rename_i e
    rw [Meter.bunch_mul, if_neg]
    intro f
    exact h0 ((by decide : ∀ x y : I, bitA 0 x = bitA 0 y → bitA 1 x = bitA 1 y → x = y) a i f e)
  rw [Matrix.mul_zero]

theorem pairB' {α : Type} [Fintype α] [DecidableEq α] (M : Meter (I × α) d) (j : J) (i : I) :
    (cut' M (bitB j 0)).P (bitB j 0 i) * (cut' M (bitB j 1)).P (bitB j 1 i) =
      (M.post Prod.fst).P i := by
  have z : ∀ j, bitB j 0 = bitA 0 ∧ bitB j 1 = bitA 1 := by decide
  rw [(z j).1, (z j).2, pair']

/-- Decoded measurements with rectangle bound `δ` on every question pair. -/
structure Raw (p : Plan QA QB h w) (s : Pack.Layout h w) (T : Rect d k) (δ : ℝ) where
  P : Fin QA → Meter ReplyA d
  Q : Fin QB → Meter ReplyB k
  pos : 0 ≤ δ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : Fin QA) (y : Fin QB) (f : ReplyA → A) (g : ReplyB → B) (u : A) (v : B),
    (∀ a b, f a = u → g b = v → p.check s x y a b = false) →
    size (((P x).post f).P u * T * ((Q y).post g).P v) ≤ δ

theorem miss_bound {r u : ℕ} {corr : Corr (Fin QA) (Fin QB) ReplyA ReplyB}
    (hQA : 0 < QA) (hQB : 0 < QB) (hw : QA * QB ≤ 2 ^ u)
    (hc : corr.IsProb) (hs : 1 - (p.played s).winProb corr ≤ tiny (r * 2 + u))
    (x : Fin QA) (y : Fin QB) :
    Square.missProb (p.played s) corr x y ≤ (2 : ℝ) ^ u * tiny (r * 2 + u) := by
  have hp : 0 < (p.played s).total := by
    rw [p.played_total]; positivity
  have h0 := Square.at_le (fun i j => mul_nonneg ((p.played s).μ_nonneg i j)
    (Square.miss_nonneg (G := p.played s) hc i j)) x y
  rw [Square.all_misses hp.ne' hc, Game.μ, show (p.played s).w x y = 1 from rfl,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hp] at h0
  apply h0.trans
  rw [mul_comm, p.played_total]
  have hle : (QA : ℝ) * (QB : ℝ) ≤ (2 : ℝ) ^ u := by exact_mod_cast hw
  exact mul_le_mul hle hs (sub_nonneg.mpr ((p.played s).winProb_le_one hc)) (by positivity)

theorem decode {r u : ℕ} {P : Fin QA → Meter ReplyA d} {Q : Fin QB → Meter ReplyB k}
    {corr : Corr (Fin QA) (Fin QB) ReplyA ReplyB}
    (hQA : 0 < QA) (hQB : 0 < QB) (hw : QA * QB ≤ 2 ^ u)
    (hc : corr.IsProb) (hs : 1 - (p.played s).winProb corr ≤ tiny (r * 2 + u))
    (hr : ∀ x y a b, size ((P x).P a * T * (Q y).P b) ^ 2 = corr x y a b) :
    Nonempty (Raw p s T (tiny r)) := by
  refine ⟨⟨P, Q, (tiny_pos _).le, ?_⟩⟩
  intro A B _ _ _ _ x y f g a b h0
  apply Square.to_amplitude (w := u) (rectHSNorm_nonneg _ _)
  rw [coarse_sq]
  apply le_trans _ (miss_bound hQA hQB hw hc hs x y)
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [hr]
  split
  · rename_i t
    have e : (p.played s).V x y i j = false := h0 _ _ t.1 t.2
    rw [e, if_neg (by decide)]
  · exact ite_nonneg le_rfl (hc.nonneg _ _ _ _)

namespace Raw
variable (r0 : Raw p s T δ) (v : p.Valid s)

/-- The three row/column representatives form a Mermin–Peres `Magic T (32 * δ)`. -/
def magic : Square.Magic T (32 * δ) where
  p i := (r0.P (p.repA i)).obs Prod.fst
  q j := (r0.Q (p.repB j)).obs Prod.fst
  pos := mul_nonneg (by norm_num) r0.pos
  test i j a b h0 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply r0.hit (p.repA i) (p.repB j) Prod.fst Prod.fst a b
    intro u t hu ht
    simp [Plan.check, v.repA_ok, v.repB_ok, hu, ht, h0]

theorem link (x : Fin QA) (y : Fin QB) (b : Bool) :
    Square.Close (2 * δ) ((cut' (r0.P x) (bitA (p.cB y))).P b * T)
      (T * (cut' (r0.Q y) (bitB (p.cB y) (p.rA x))).P b) := by
  let f := bitA (p.cB y)
  let g := bitB (p.cB y) (p.rA x)
  have m (i j : Bool) (e : i ≠ j) :
      size ((cut' (r0.P x) f).P i * T * (cut' (r0.Q y) g).P j) ≤ δ := by
    rw [cut', cut', twice, twice]
    apply r0.hit x y
    intro a t ha ht
    have l : sign a.1 (p.cB y) ≠ colsign t.1 (p.cB y) (p.rA x) := fun l =>
      e (ha.symm.trans (l.trans ht))
    simp [Plan.check, l]
  have h1 := m b (!b) (by cases b <;> decide)
  have h2 := m (!b) b (by cases b <;> decide)
  have oth (M : Meter Bool d) (x : Bool) : M.P (!x) = 1 - M.P x := by
    rw [eq_sub_iff_add_eq]; cases x <;> simpa [Fintype.sum_bool, add_comm] using M.ok.total
  have oth' (M : Meter Bool k) (x : Bool) : M.P (!x) = 1 - M.P x := by
    rw [eq_sub_iff_add_eq]; cases x <;> simpa [Fintype.sum_bool, add_comm] using M.ok.total
  rw [oth'] at h1
  rw [oth] at h2
  exact Nine.two_blocks h1 h2

def mirrorR (i : J) (a : I) :=
  (cut' (r0.Q (p.repB 0)) (bitB 0 i)).P (bitA 0 a) *
    (cut' (r0.Q (p.repB 1)) (bitB 1 i)).P (bitA 1 a)

def mirrorL (j : J) (b : I) :=
  (cut' (r0.P (p.repA 0)) (bitA j)).P (bitB j 0 b) *
    (cut' (r0.P (p.repA 1)) (bitA j)).P (bitB j 1 b)

include v in
theorem first (x : Fin QA) (a : I) :
    Square.Close (4 * δ) (((r0.P x).post Prod.fst).P a * T) (T * r0.mirrorR (p.rA x) a) := by
  have h0 := r0.link x (p.repB 0) (bitA 0 a)
  have k0 := r0.link x (p.repB 1) (bitA 1 a)
  rw [v.repB_ok] at h0 k0
  rw [mirrorR, ← pair']
  exact (join (Meter.proj _ _) (Meter.proj _ _) h0 k0).mono (by linarith)

include v in
theorem last (y : Fin QB) (b : I) :
    Square.Close (4 * δ) (r0.mirrorL (p.cB y) b * T) (T * ((r0.Q y).post Prod.fst).P b) := by
  have h0 := r0.link (p.repA 0) y (bitB (p.cB y) 0 b)
  have k0 := r0.link (p.repA 1) y (bitB (p.cB y) 1 b)
  rw [v.repA_ok] at h0 k0
  rw [mirrorL, ← pairB' _ (p.cB y)]
  exact (join (Meter.proj _ _) (Meter.proj _ _) h0 k0).mono (by linarith)

theorem replace (x : Fin QA) (y : Fin QB) (a b : I) :
    Square.Close (16 * δ)
      (((r0.magic v).p (p.rA x)).P a * T * ((r0.magic v).q (p.cB y)).P b)
      (((r0.P x).post Prod.fst).P a * T * ((r0.Q y).post Prod.fst).P b) := by
  have l := r0.first v (p.repA (p.rA x)) a
  have t := r0.last v (p.repB (p.cB y)) b
  rw [v.repA_ok] at l
  rw [v.repB_ok] at t
  have hA := (l.trans (r0.first v x a).symm).rproj (((r0.Q (p.repB (p.cB y))).post Prod.fst).proj b)
  have hB := (t.symm.trans (r0.last v y b)).lproj (((r0.P x).post Prod.fst).proj a)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc] at hB
  exact (hA.trans hB).mono (by linarith)

theorem preimage {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (x : Fin QA) (y : Fin QB) (a b : I) (f : I → A) (g : K → B) (u : A) (v' : B)
    (z : ∀ i l, f i = u → g l = v' → p.board s (x, a) (y, b) i l = false) :
    size (((r0.P x).post (f ∘ Prod.snd)).P u *
      (((r0.P x).post Prod.fst).P a * T * ((r0.Q y).post Prod.fst).P b) *
      ((r0.Q y).post (g ∘ Prod.snd)).P v') ≤ δ := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ _ (((r0.Q y).post _).P v'), Nine.both, Nine.both]
  apply r0.hit x y
  rintro ⟨i, r⟩ ⟨l, t⟩ k0 h0
  simp only [Prod.mk.injEq, Function.comp_apply] at k0 h0
  obtain ⟨kr, rfl⟩ := k0
  obtain ⟨rfl, ht⟩ := h0
  simp only [Plan.check, z _ _ kr ht, Bool.and_false]

end Raw

/-- Delivered payload measurements on a single normalized state after ONE `Double.Lift`. -/
structure Delivered (p : Plan QA QB h w) (s : Pack.Layout h w) (T : Rect d k) (ρ : ℝ) where
  P : SlotA QA → Meter I d
  Q : SlotB QB → Meter K k
  pos : 0 ≤ ρ
  hit : ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u : SlotA QA) (v : SlotB QB), p.compat u v →
    ∀ (f : I → A) (g : K → B) (a : A) (b : B),
    (∀ i j, f i = a → g j = b → p.board s u v i j = false) →
    size (((P u).post f).P a * T * ((Q v).post g).P b) ≤ ρ

def Raw.deliver (r0 : Raw p s T δ) (v : p.Valid s) (l : Lift (r0.magic v)) :
    Delivered p s l.state (29542 * δ) where
  P u := l.left (p.rA u.1, u.2) ((r0.P u.1).post Prod.snd)
  Q t := l.right (p.cB t.1, t.2) ((r0.Q t.1).post Prod.snd)
  pos := mul_nonneg (by norm_num) r0.pos
  hit := by
    intro A B _ _ _ _ u t hc f g a b z
    rw [Lift.left, Lift.right, read_pull, read_pull]
    apply le_trans _ (show 920 * (32 * δ) + 6 * (17 * δ) ≤ 29542 * δ by linarith)
    apply l.send (p.rA u.1, u.2) (p.cB t.1, t.2) hc _ _ a b (mul_nonneg (by norm_num) r0.pos)
    rw [twice, twice]
    have t0 := (((r0.replace v u.1 t.1 u.2 t.2).lproj
      (((r0.P u.1).post (f ∘ Prod.snd)).proj a)).rproj
        (((r0.Q t.1).post (g ∘ Prod.snd)).proj b)).bound
    apply t0.trans
    have m0 := r0.preimage u.1 t.1 u.2 t.2 f g a b z
    linarith only [m0]

/-! Convert `Meter I d` / `Meter K k` into `Trit.Obs` (`Square.Obs`) without loss. -/
def embedJ (a : J) : I := a.castSucc
def embedK (b : K) : I := b.castSucc.castSucc

theorem face_embedJ (M : Meter I d) (f : I → J) (a : J) :
    Trit.face (M.obs (embedJ ∘ f)) a = (M.post f).P a := by
  have hcomp (x : J) : (M.obs (embedJ ∘ f)).P (embedJ x) = (M.post f).P x := by
    change M.bunch (embedJ ∘ f) (embedJ x) = M.bunch f x
    simp only [Meter.bunch, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : embedJ (f i) = embedJ x ↔ f i = x := by
      constructor
      · intro h; exact Fin.ext (by simpa [embedJ] using congrArg Fin.val h)
      · intro h; rw [h]
    simp [this]
  have h3 : (M.obs (embedJ ∘ f)).P 3 = 0 := by
    change M.bunch (embedJ ∘ f) 3 = 0
    simp only [Meter.bunch, Function.comp_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hne : embedJ (f i) ≠ 3 := by
      have hlt : (f i).val < 3 := (f i).isLt
      intro hEq
      have hv := congrArg Fin.val hEq
      simp [embedJ] at hv
      omega
    simp [hne]
  fin_cases a
  · exact hcomp 0
  · exact hcomp 1
  · rw [show (⟨2, by decide⟩ : J) = 2 by rfl, Trit.face_last, h3, add_zero]
    exact hcomp 2

theorem reply_embedK (N : Meter K k) (b : K) :
    Trit.reply (N.obs embedK) b = N.P b := by
  have h0 : (N.obs embedK).P 0 = N.P 0 := by
    change N.bunch embedK 0 = N.P 0
    simp only [Meter.bunch, Fin.sum_univ_two]
    have e0 : embedK 0 = 0 := by decide
    have e1 : embedK 1 ≠ 0 := by decide
    simp [e0, e1]
  fin_cases b
  · exact h0
  · change 1 - (N.obs embedK).P 0 = N.P 1
    rw [h0]
    have ht := N.ok.total
    rw [Fin.sum_univ_two] at ht
    rw [← ht]
    abel

theorem extract {a : ℕ} {f : Prism.Plan (h * 2) w}
    (r0 : Raw p s T (tiny (a + 15))) (ht : size T = 1)
    (v : p.Valid s) (gv : Prism.valid s f = true) (fb : BlockWing.Forbids s f a) :
    False := by
  have h15 : (29542 : ℝ) * tiny (a + 15) ≤ tiny a := by
    refine (mul_le_mul_of_nonneg_right (show (29542 : ℝ) ≤ 2 ^ 15 by norm_num)
      (tiny_pos _).le).trans ?_
    exact tiny_mul (by omega)
  have h256 : 256 * (32 * tiny (a + 15)) ≤ 1 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (show (256 : ℝ) * 32 ≤ 2 ^ 13 by norm_num)
      (tiny_pos _).le).trans ?_
    exact (tiny_mul (k := 0) (by omega)).trans (tiny_one 0)
  obtain ⟨l⟩ := lift_exists (r0.magic v) ht h256
  let del := r0.deliver v l
  let X : Fin (h * 2) → Obs _ := fun i =>
    (del.P (p.x (Pack.place i))).obs (embedJ ∘ Pack.fold (Pack.branch i))
  let Q : Clip.Bits w _ := fun j => (del.Q (p.y j)).obs embedK
  have hu : ∀ q ∈ Clip.rules s, ∀ i t, q.accept i t = false →
      size (Trit.face (X q.x) i * l.state * Trit.reply (Q q.y) t) ≤ tiny a := by
    intro q hq i t bad
    rw [face_embedJ, reply_embedK]
    obtain ⟨u0, hu0⟩ := Pack.fold_surj (Pack.branch q.x) i
    have hpair := Pack.rect_bad s hq (a := u0) (b := t) (by rw [hu0, bad])
    have hc := v.all _ hpair.1
    have hhit := del.hit (p.x (Pack.place q.x)) (p.y q.y) hc
      (Pack.fold (Pack.branch q.x)) id i t (by
        intro a0 b0 ha0 hb0
        change b0 = t at hb0
        simp only [Plan.board, v.first, v.last]
        exact (Pack.rect_bad s hq (by rw [ha0, hb0, bad])).2)
    have hid : ((del.Q (p.y q.y)).post id).P t = (del.Q (p.y q.y)).P t := by
      simp [Meter.post, Meter.bunch]
    rw [hid] at hhit
    exact hhit.trans h15
  exact fb l.norm (Prism.straight (tiny_pos _).le hu)
    (BlockWing.from_rect gv (Clip.read_raw hu) (tiny_pos _).le)

theorem qValue_bound [NeZero QA] [NeZero QB] {a u : ℕ} {f : Prism.Plan (h * 2) w}
    (hw : QA * QB ≤ 2 ^ u) (v : p.Valid s) (gv : Prism.valid s f = true)
    (fb : BlockWing.Forbids s f a) :
    (p.cgame s).qValue ≤ 1 - tiny ((a + 15) * 2 + u) := by
  change (p.cgame s).toGame.qValue ≤ _
  rw [← (p.labels s).q_eq]
  apply (p.played s).qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d, k, _, _, T, P, Q, ht, hp, hq, hr⟩ := Mux.asymmetric S
  let P' : Fin QA → Meter ReplyA d := fun x => ⟨P x, hp x⟩
  let Q' : Fin QB → Meter ReplyB k := fun y => ⟨Q y, hq y⟩
  obtain ⟨r0⟩ := decode (p := p) (s := s) (T := T) (P := P') (Q := Q')
    (r := a + 15) (u := u) (NeZero.pos QA) (NeZero.pos QB) hw
    S.corr_isProb (sub_le_comm.mp e.le) hr
  exact extract r0 ht v gv fb

/-- Closed separation record for a `QA × QB`, `16 × 8` single-square game. -/
structure Result (G : CGame) (QA QB b : ℕ) : Prop where
  valid : G.IsValid
  nX : G.nX = QA
  nY : G.nY = QB
  nA : G.nA = 16
  nB : G.nB = 8
  weights : G.weights.length = QA * QB
  co : G.coValue = 1
  q : G.qValue ≤ 1 - tiny b
  strict : G.qValue < 1

theorem close [NeZero QA] [NeZero QB] [NeZero h] [NeZero w] {n m a u : ℕ}
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j * g = g * j)
    {c : Board n m} {p0 : Wire.Plan n w} {o : Fin (h * 2) → Clip.Origin n m w}
    (solved : Sync.Solved c) (gp : Pack.paired s = true)
    (ha : Clip.honest c p0 s o = true) (hk : Wire.valid c p0 = true)
    (hw : QA * QB ≤ 2 ^ u) (v : p.Valid s)
    {f : Prism.Plan (h * 2) w} (gv : Prism.valid s f = true)
    (fb : BlockWing.Forbids s f a) :
    Result (p.cgame s) QA QB ((a + 15) * 2 + u) := by
  have hco := coValue_one p s hj hc solved gp ha hk
  have hq := qValue_bound hw v gv fb
  refine ⟨?_, rfl, rfl, rfl, rfl, p.cgame_count s, hco, hq,
    hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms coValue_one
#print axioms qValue_bound
#print axioms close
end Sound
end MIPStar.Connes.Tradeoff.SingleRect
