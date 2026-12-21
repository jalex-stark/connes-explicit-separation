import Connes.GapFormal.PassLift

/-! costshift.tex. Old-question strategies chosen with private tapes (sec:freegame). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Passage
open Signal (Draw)
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgePath
open BridgeWalsh (ip ip_self ip_sum_r ip_smul_r ip_adj ip_adj' sq_scale sq_sub sq_unit)
open BridgeHybrid (group part part_mul)
open Matrix Finset Real
open scoped Kronecker MatrixOrder ComplexOrder Classical

section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

section

/-- A uniform sample given just the old question, coupled to the actual seed by an additive
change of private tape. Only the coupling identity is needed for soundness. -/
structure Fiber {Q V : Type} [AddCommGroup V] (p : Twist V)
    (ask : V → Q) (K : Scheme Q V) where
  sample : Q → V → V
  factor : ∀ s k u, p.bit u (sample (ask s) (s+k)) = (p.bit u s ^^ K.mark (ask s) u k)

variable {Q V I A B ι : Type} [Fintype Q] [AddCommGroup V] [Fintype V] [Fintype I]
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι]
    [DecidableEq Q] [DecidableEq V] [DecidableEq I]
    (T : Tags Q V I A B) (J : Projectors A ι) (X : Projectors V ι)
    (p : Twist V)
local notation "Z" => Q × V

variable (d : Fiber p T.ask T.scheme)

/-- For fixed shared branch r and private tape k this is an old-game measurement. -/
def privateRead (r k : V) (q : Q) :=
  group (reflect X (fun u => p.bit u (d.sample q k + r)) J) T.old

/-- Observable implementing a move by a specified vector. -/
def move (x : V) := obs X (fun u => p.bit u x)

omit [Fintype Q] [Fintype I] [Fintype A] [Fintype B] [DecidableEq Q] [DecidableEq V]
  [DecidableEq I] in
/-- Express the private move through the common translation and local walk. -/
lemma forward (s k r : V) :
    move X p (d.sample (T.ask s) (s+k)+r) =
    move X p (s+r) * walk T.scheme X (T.ask s) k := by
  rw [move,move,Travel.walk,obs_mul]
  refine congrArg (obs X) (funext fun u => ?_)
  rw [p.right,d.factor,p.right]
  simp only [Bool.xor_assoc]
  rw [Bool.xor_comm (T.scheme.mark _ _ _)]

omit [Fintype Q] [Fintype I] [Fintype A] [Fintype B] [DecidableEq Q] [DecidableEq V]
  [DecidableEq I] in
/-- Factor the private move in the opposite order. -/
lemma backward (s k r : V) :
    move X p (d.sample (T.ask s) (s+k)+r) =
    walk T.scheme X (T.ask s) k * move X p (s+r) := by
  rw [forward,move,Travel.walk,obs_mul,obs_mul]
  exact congrArg (obs X) (funext fun _ => Bool.xor_comm _ _)

variable {C : Type} [Fintype C] [DecidableEq C] (f : V → I → C)

omit [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq V] in
/-- Read the privately shifted answer by conjugating the recovered summary. -/
lemma shifted (s k r : V) (c : C) :
    (group (privateRead T J X p d r (s+k) (T.ask s)) (f s)).E c =
      (move X p (s+r))ᴴ * (shift T f J X k s).E c * move X p (s+r) := by
  rw [privateRead,Travel.regroup,reflect_group,shift,recovered,restore,Travel.regroup,reflect_group]
  let H := group J (fun a => f s (T.old a))
  let b := move X p (d.sample (T.ask s) (s+k)+r)
  change b * H.E c * b =
    _ * (walk T.scheme X (T.ask s) k * H.E c * walk T.scheme X (T.ask s) k) * _
  have h : (move X p (s+r))ᴴ = move X p (s+r) := obs_star _ _
  rw [h]
  conv_lhs => lhs; lhs; rw [show b = _ from forward T X p d s k r]
  conv_lhs => rhs; rw [show b = _ from backward T X p d s k r]
  simp only [Matrix.mul_assoc]

end

/-! A strategy for the old game on any shared branch (sec:freegame). -/
variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (v : ι × κ → ℂ)

section

/-- Rejection by the original summary comparison at a fixed seed. -/
def loses (s : V) (i : I) (o : O) := mismatch (f s i) (g s o)

/-- Lower loss on the old questions, with any subnormalization of the shared vector. -/
def Prior (a : V → Q) (b : V → W) (f : V → I → C) (g : V → O → C) (δ : ℝ) :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (w : ι × κ → ℂ) (M : Q → Projectors I ι) (N : W → Projectors O κ),
    δ*N₂ w ≤ (U V).E (fun s => event w (M (a s)) (N (b s)) (loses f g s))

/-- Loss of the private strategy before shifting the vector. -/
def before (r s k l : V) :=
  event v (privateRead T J X p d r k (T.ask s)) (privateRead S L Y p e r l (S.ask s))
    (loses f g s)

/-- Disagreement of recovered summaries on a given input. -/
def result (s k l : V) := event v (shift T f J X k s) (shift S g L Y l s) mismatch
/-- Apply the common translation on both tensor factors. -/
def shiftedVector (r s : V) := (move X p (s+r) ⊗ₖ move Y p (s+r)) *ᵥ v

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Identify private loss with the recovered comparison after moving the state. -/
lemma coupling (r s k l : V) :
    before T S f g J L X Y p d e v r s (s+k) (s+l) =
    result T S f g J L X Y (shiftedVector X Y p v r s) s k l := by
  have a := BridgeHybrid.event_group v (privateRead T J X p d r (s+k) (T.ask s))
    (privateRead S L Y p e r (s+l) (S.ask s)) (f s) (g s) mismatch
  refine a.symm.trans ?_
  simp only [event,shifted,result,shiftedVector,BridgeJoin.pair_factor]

end

/-! Counting measure on the shared branch, uniform over two tapes and seed (sec:freegame). -/
variable (D : Projectors B κ) {δ : ℝ}
local notation "K₀" => V × V × V

section

/-- Evaluate recovered loss for a seed and two private tapes on one branch. -/
def evaluate (w : V → V → ι × κ → ℂ) (t : K₀) (r : V) :=
  result T S f g J L X Y (w r t.2.2) t.2.2 t.1 t.2.1

/-- Average the counting sum over branches with uniform seed and private tapes. -/
def run (w : V → V → ι × κ → ℂ) :=
  (U (K₀)).E fun t => ∑ r, evaluate T S f g J L X Y w t r

/-- Right seed projector applied to the shared vector. -/
def basis (r : V) := ((1 : Op ι) ⊗ₖ coarse D T.seed r) *ᵥ v

/-- Move the seed branch to the newly sampled seed. -/
def shiftedBranch (r : V) := shiftedVector X Y p (basis T v D r) r

/-- A pointwise lower bound passes to expectation. -/
lemma lower {A : Type} [Fintype A] (μ : Draw A) {b : ℝ} {x : A → ℝ}
    (h : ∀ a, b ≤ x a) : b ≤ μ.E x :=
  (μ.const b).symm.le.trans (μ.mono h)

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Use the old game gap independently on each shared branch. -/
lemma private_gap (h : Prior T.ask S.ask f g δ) (r : V) :
    δ*N₂ v ≤ (U (K₀)).E fun t =>
      result T S f g J L X Y (shiftedVector X Y p v r t.2.2) t.2.2 t.1 t.2.1 := by
  simp only [Wire.uniform_prod,← coupling (d:=d) (e:=e)]
  let b := before T S f g J L X Y p d e v r
  have j (k l : V) : δ*N₂ v ≤ (U V).E (fun s => b s k l) :=
    h v (privateRead T J X p d r k) (privateRead S L Y p e r l)
  have a := lower (U V) fun k => lower (U V) (j k)
  have z (φ : V → V → V → ℝ) :
      (U V).E (fun k => (U V).E fun l => (U V).E fun s => φ s k l) =
      (U V).E (fun s => (U V).E fun k => (U V).E fun l => φ s k l) := by
    rw [Draw.flip (f:=fun s k => (U V).E fun l => φ s k l)]
    exact Draw.cong _ fun k => Draw.flip _ _ _
  refine a.trans (le_of_eq ?_)
  change _ = (U V).E (fun k => (U V).E fun l => (U V).E fun s => b s (s+k) (s+l))
  rw [z b,z (fun s k l => b s (s+k) (s+l))]
  refine Draw.cong _ fun s => ?_
  simp only [← Equiv.coe_addLeft,Wire.uniform_equiv]
  exact (Wire.uniform_equiv (Equiv.addLeft s) (fun k => (U V).E (b s k))).symm

end

/-! Normalization of the branch change (sec:freegame). -/
section

omit [Fintype Q] [Fintype I] [Fintype A] [DecidableEq Q] [DecidableEq I] in
/-- Summing the original branch energies recovers the squared norm. -/
lemma basis_total : ∑ r, N₂ (basis T v D r) = N₂ v := by
  have a := total ((right ι).pvm (group D T.seed)) v
  exact a

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Sum the old gap lower bounds over the moved branches. -/
lemma branch_lower (h : Prior T.ask S.ask f g δ) :
    δ*N₂ v ≤ run T S f g J L X Y (shiftedBranch T X Y p v D) := by
  rw [← basis_total T v D,mul_sum,run,Draw.sum]
  exact sum_le_sum fun r _ =>
    private_gap T S f g J L X Y p d e (basis T v D r) h r

omit [DecidableEq V] in
/-- A uniform sum of a repeated term recovers the counting sum. -/
lemma count (x : V → ℝ) : (U V).E (fun s => ∑ _ : V, x s) = ∑ s, x s := by
  simp only [Draw.E,Draw.uniform,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero (α:=V) :
    (Fintype.card V:ℝ) ≠ 0),one_mul]

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Remove an unused branch index against the uniform seed normalization. -/
lemma unroll (w : V → ι × κ → ℂ) :
    run T S f g J L X Y (fun _ => w) = (U V).E (fun k => (U V).E (fun l =>
      ∑ s, result T S f g J L X Y (w s) s k l)) := by
  simp only [run,evaluate,Wire.uniform_prod,count]

end

/-! Changing the shared state under the loss projection (sec:freegame). -/

/-- Mean squared cost of replacing translated branches by one vector per seed. -/
def fare (w : V → V → ι × κ → ℂ) (a : V → ι × κ → ℂ) :=
  (U V).E fun s => ∑ r, N₂ (a s - w r s)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Changing the state increases root rejection by at most its distance. -/
lemma difference (z a : ι × κ → ℂ) (s k l : V) :
    result T S f g J L X Y z s k l ≤
    (√(result T S f g J L X Y a s k l)+√(N₂ (a-z)))^2 := by
  apply (sqrt_le_iff.mp _).2
  rw [← chord,chord_symm]
  exact BridgeJoin.event_shift _ _ _ _ _

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Transfer the averaged comparison to a new array of states. -/
lemma change (w : V → V → ι × κ → ℂ) (a : V → ι × κ → ℂ) :
    √(run T S f g J L X Y w) ≤
    √(run T S f g J L X Y (fun _ => a)) + √(fare w a) := by
  have u : (U (K₀)).E (fun t => ∑ r, N₂ (a t.2.2 - w r t.2.2)) = fare w a := by
    simp only [Wire.uniform_prod,Draw.const,fare]
  rw [← u]
  refine Draw.triangle _ (fun _ => sum_nonneg fun _ _ => event_nn _ _ _ _)
    (fun _ => sum_nonneg fun _ _ => sq_nonnegative _) fun t => ?_
  exact (sqrt_le_iff.mp (Signal.sum_triangle
    (fun r => show 0 ≤ evaluate T S f g J L X Y (fun _ => a) t r from event_nn _ _ _ _)
    (fun r => sq_nonnegative (a t.2.2 - w r t.2.2))
    (fun r => difference T S f g J L X Y (w r t.2.2) (a t.2.2) _ _ _))).2

end

/-! Identifying the result on the first seed projection (sec:freegame). -/
set_option maxHeartbeats 320000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

variable {Q W V I O A B C ι κ : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
  [Fintype κ] [DecidableEq κ]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (J : Projectors A ι) (L : Projectors B κ) (X : Projectors V ι) (Y : Projectors V κ)
    (p : Twist V) (d : Fiber p T.ask T.scheme) (e : Fiber p S.ask S.scheme)
    (v : ι × κ → ℂ)
variable (D : Projectors B κ) {δ : ℝ}
local notation "K₀" => V × V × V

variable (P : Projectors A ι)
local notation "lft" => (left (ι:=ι) κ)
local notation "rgt" => (right (κ:=κ) ι)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- Identify the lifted seed comparison with the original bipartite event. -/
lemma unlift (w : ι × κ → ℂ) (s k l : V) :
    risk (shift T f (pvm lft J) (pvm lft X) k s)
      (shift S g (pvm rgt L) (pvm rgt Y) l s) w mismatch =
    result T S f g J L X Y w s k l := by
  simp only [shift,recovered,restore,lift_reflect,lift_group,played,result]

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Collapse the repeated array onto the first party's seed projections. -/
lemma collapse :
    run T S f g J L X Y (fun _ => dataVector S (pvm lft P) v) =
    averaged T S f g (pvm lft P) v (pvm lft J) (pvm rgt L) (pvm lft X) (pvm rgt Y) := by
  rw [unroll,averaged]
  refine Draw.cong _ fun k => Draw.cong _ fun l => ?_
  simp only [joined,unlift]

include d e in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Bound the old root gap by the movement price and the recovered comparison. -/
theorem price_le (h : Prior T.ask S.ask f g δ) :
    √(δ*N₂ v) ≤ √(fare (shiftedBranch T X Y p v D) (dataVector S (pvm lft P) v)) +
      √(averaged T S f g (pvm lft P) v (pvm lft J) (pvm rgt L) (pvm lft X) (pvm rgt Y)) := by
  rw [add_comm,← collapse]
  exact (sqrt_le_sqrt (branch_lower T S f g J L X Y p d e v D h)).trans
    (change T S f g J L X Y _ _)

end MIPStar.GapFormal.ScalePrice.Passage
