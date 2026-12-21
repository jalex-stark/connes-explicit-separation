import Connes.GapFormal.MarchLabels
import Connes.GapFormal.LiftChannel

/-! sec:packed. Distances with counting measure over seeds and summaries. -/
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

variable {V C ι : Type} [Fintype V] [Fintype C] [Fintype ι] [DecidableEq ι]

/-- Euclidean distance between arrays indexed by seeds and summaries. -/
def length (a b : V → C → ι → ℂ) := √(∑ s, ∑ c, N₂ (a s c - b s c))

omit [DecidableEq ι] in
/-- The array distance obeys the triangle inequality. -/
lemma triangle (a b d : V → C → ι → ℂ) :
    length a d ≤ length a b + length b d := by
  refine Signal.sum_triangle (fun _ => sum_nonneg fun _ _ => sq_nonnegative _)
    (fun _ => sum_nonneg fun _ _ => sq_nonnegative _) fun s => ?_
  refine (sqrt_le_iff.mp (Signal.sum_triangle
    (fun c => sq_nonnegative (a s c - b s c))
    (fun c => sq_nonnegative (b s c - d s c)) ?_)).2
  intro c
  rw [← chord_sq,← chord,← chord]
  exact pow_le_pow_left₀ (chord_nn _ _) (chord_triangle _ _ _) _

omit [DecidableEq ι] in
/-- The array distance is symmetric. -/
lemma reverse (a b : V → C → ι → ℂ) : length a b = length b a := by
  unfold length
  congr 1
  refine sum_congr rfl fun s _ => sum_congr rfl fun c _ => ?_
  rw [← chord_sq,chord_symm,chord_sq]

/-- Project each vector of a seed array into its summary outcomes. -/
def see (M : V → Projectors C ι) (w : V → ι → ℂ) (s : V) (c : C) := (M s).E c *ᵥ w s

/-- Reading a common measurement preserves array distance. -/
lemma isometry (M : V → Projectors C ι) (v w : V → ι → ℂ) :
    length (see M v) (see M w) = √(∑ s, N₂ (v s - w s)) := by
  simp only [length,see,← mulVec_sub,total]

/-- Distance between two commuting readouts is given by their mismatch costs. -/
lemma across [DecidableEq C] {M N : V → Projectors C ι} (w : V → ι → ℂ)
    (h : ∀ s, Apart (M s) (N s)) :
    length (see M w) (see N w) = √2 * √(∑ s, risk (M s) (N s) (w s) mismatch) := by
  unfold length see
  simp only [opposite _ (h _),← mul_sum,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

end

/-! sec:packed. The merged seed and summary comparison at 11. -/
section
set_option maxHeartbeats 280000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel

variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)

/-- Compare both the seed and summary in one event. -/
def disagree (a : A) (b : B) := mismatch (ticket S g a) (ticket T f b)
/-- Cost of the merged seed and summary event. -/
def merged := risk P D v (disagree T S f g)

variable {P D}

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [DecidableEq Q] [DecidableEq W]
  [DecidableEq I] [DecidableEq O] in
/-- The merged comparison controls the distance of the two known arrays. -/
lemma both (h : Apart P D) :
    length (certified S P v g) (certified T D v f) = √2 * √(merged T S f g P D v) := by
  simp only [length,ticket_eq]
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have e := opposite v (h.coarsen (ticket S g) (ticket T f))
  rw [Fintype.sum_prod_type,readout v h] at e
  exact congrArg Real.sqrt e

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [Fintype C] [DecidableEq Q]
  [DecidableEq W] [DecidableEq I] [DecidableEq O] in
/-- A seed mismatch alone costs at most the merged event. -/
lemma seeds (h : Apart P D) :
    risk (group P S.seed) (group D T.seed) v mismatch ≤ merged T S f g P D v := by
  rw [readout v h]
  refine risk_mono v P D ?_
  intro a b
  simp only [disagree,mismatch,decide_eq_true_eq,ticket]
  exact fun e he => e (congrArg Prod.fst he)

omit [Fintype Q] [Fintype W] [Fintype I] [Fintype O] [DecidableEq Q] [DecidableEq W]
  [DecidableEq I] [DecidableEq O] in
/-- Change the input seed projection under a common measurement. -/
lemma first (h : Apart P D) (H : V → Projectors C ι) :
    length (see H (dataVector S P v)) (see H (dataVector T D v)) ≤
      √2 * √(merged T S f g P D v) := by
  rw [isometry,← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  refine sqrt_le_sqrt ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (seeds T S f g v h)
    (by norm_num : (0:ℝ) ≤ 2))
  have e := opposite v (h.coarsen S.seed T.seed)
  simp only [dataVector,group] at e ⊢
  exact e.le

end

/-! sec:packed. The two end comparisons with data. -/
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096
local notation "N₂" => BridgeJoin.sq
local notation "U" => Draw.uniform
open BridgeJoin (sq_nonnegative)
local notation "coarse" => BridgeHybrid.part
open BridgeHybrid (mismatch)
open Travel

section
variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)
variable (J : Projectors A ι) (L : Projectors B ι) (X Y : Projectors V ι)

/-- Sum the recovery penalties over all data outcomes. -/
def charge (k : V) := ∑ b, penalty T J X D v b k
/-- Recovered measurement at a fixed tape and seed. -/
def shift (k s : V) := recovered T J X f s k

omit [Fintype Q] [Fintype I] [DecidableEq Q] [DecidableEq V] in
/-- The recovery penalty sum is nonnegative. -/
lemma charge_nn (k : V) : 0 ≤ charge T D v J X k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split; exact sq_nonnegative _; exact le_rfl

variable {P D J L X Y}
omit [Fintype Q] [DecidableEq Q] in
/-- Compare a recovered endpoint with its known data array. -/
lemma endpoint (h : Apart J D) (d : Apart X D) (k : V) :
    length (see (shift T f J X k) (dataVector T D v)) (certified T D v f) ≤
      √2*√(charge T D v J X k) := by
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  exact sqrt_le_sqrt (measured T v f h d k)

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] [DecidableEq V] in
/-- The two shifted measurements commute across the players. -/
lemma shifted_apart (e : Apart J L) (h : Apart J Y) (p : Apart X L)
    (q : Apart X Y) (k l s : V) :
    Apart (shift T f J X k s) (shift S g L Y l s) := by
  have d := e.reflectL (fun u => T.scheme.mark (T.ask s) u k) p
  have r := h.reflectL (fun u => T.scheme.mark (T.ask s) u k) q
  have b := (d.symm.reflectL (fun u => S.scheme.mark (S.ask s) u l) r.symm).symm
  exact (b.coarsen T.old S.old).coarsen (f s) (g s)

end

/-! sec:packed. Four steps from one recovered summary to the other. -/
section
variable {V C ι : Type} [Fintype V] [Fintype C] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Combine two endpoint charges and two copies of the merged comparison. -/
lemma chain {a b c d e : V → C → ι → ℂ} {x y z : ℝ} (ab : length a b ≤ √2*x)
    (bc : length b c ≤ √2*y) (dc : length d c = √2*x) (ed : length e d ≤ √2*z) :
    length a e ≤ √2*(2*x+y+z) := by
  have r := triangle a b e
  have t := triangle b c e
  have s := triangle c d e
  rw [reverse c d,reverse d e] at s
  linarith only [r,t,s,ab,bc,dc,ed]

section
variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)
variable (J : Projectors A ι) (L : Projectors B ι) (X Y : Projectors V ι)

/-- Total disagreement of the two recovered summaries on a common seed branch. -/
def joined (k l : V) := ∑ s, risk (shift T f J X k s) (shift S g L Y l s)
  (dataVector S P v s) mismatch

omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- The recovered disagreement is nonnegative. -/
lemma joined_nn (k l : V) : 0 ≤ joined T S f g P v J L X Y k l :=
  sum_nonneg fun _ _ => risk_nn _ _ _ _

variable {P D J L X Y}
    (hd : Apart P D) (hj : Apart J D) (hx : Apart X D)
    (hl : Apart L P) (hy : Apart Y P) (e : Apart J L) (h : Apart J Y)
    (p : Apart X L) (q : Apart X Y)

include hd hj hx hl hy e h p q in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Pass between the recovered endpoints through the two known arrays. -/
theorem junction (k l : V) :
    √(joined T S f g P v J L X Y k l) ≤
      2*√(merged T S f g P D v) + √(charge T D v J X k) + √(charge S P v L Y l) := by
  have a := chain (first T S f g v hd (shift T f J X k)) (endpoint T f v hj hx k)
    (both T S f g v hd) (endpoint S g v hl hy l)
  rw [across _ (shifted_apart T S f g e h p q k l)] at a
  exact le_of_mul_le_mul_left a (by positivity : (0:ℝ) < √2)

end

end

/-! sec:packed. Two independent fibers, with the merged charge twice. -/
section

/-- Average a root comparison with one fixed term. -/
lemma fixed {A : Type} [Fintype A] (p : Draw A) {a : ℝ} {x y : A → ℝ}
    (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, √(y i) ≤ a+√(x i)) :
    √(p.E y) ≤ a + √(p.E x) := by
  have e := p.triangle (fun _ => sq_nonneg a) hx
    (h:=y) (fun i => by rw [sqrt_sq ha]; exact (sqrt_le_iff.mp (h i)).2)
  rwa [Draw.const,sqrt_sq ha] at e

/-- Average over independent private draws on both sides. -/
lemma pair {A B : Type} [Fintype A] [Fintype B] (p : Draw A) (q : Draw B)
    {a : ℝ} {x : A → ℝ} {y : B → ℝ} {z : A → B → ℝ}
    (ha : 0 ≤ a) (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j)
    (h : ∀ i j, √(z i j) ≤ a+√(x i)+√(y j)) :
    √(p.E (fun i => q.E (z i))) ≤ a+√(p.E x)+√(q.E y) := by
  rw [add_right_comm a]
  refine fixed p (by positivity) hx ?_
  intro i
  rw [add_right_comm a]
  exact fixed q (by positivity) hy (h i)

variable {Q W V I O A B C ι : Type} [Fintype Q] [Fintype W] [Fintype I] [Fintype O]
    [AddCommGroup V] [Fintype V] [Fintype A] [Fintype B] [Fintype C] [Fintype ι]
    [DecidableEq ι] [DecidableEq Q] [DecidableEq W] [DecidableEq V]
    [DecidableEq I] [DecidableEq O] [DecidableEq C]
    (T : Tags Q V I A B) (S : Tags W V O B A)
    (f : V → I → C) (g : V → O → C)
    (P : Projectors A ι) (D : Projectors B ι) (v : ι → ℂ)
variable (J : Projectors A ι) (L : Projectors B ι) (X Y : Projectors V ι)

/-- Recovered comparison averaged over the two private tapes. -/
def averaged := (U V).E fun k => (U V).E (joined T S f g P v J L X Y k)

variable {P D J L X Y}
    (hd : Apart P D) (hj : Apart J D) (hx : Apart X D)
    (hl : Apart L P) (hy : Apart Y P) (e : Apart J L) (h : Apart J Y)
    (p : Apart X L) (q : Apart X Y)

include hd hj hx hl hy e h p q in
omit [Fintype Q] [Fintype W] [DecidableEq Q] [DecidableEq W] in
/-- Charge the averaged comparison to the merged and endpoint costs. -/
theorem averaged_le :
    √(averaged T S f g P v J L X Y) ≤
      2*√(merged T S f g P D v) + √((U V).E (charge T D v J X)) +
        √((U V).E (charge S P v L Y)) :=
  pair (U V) (U V) (by positivity) (charge_nn T D v J X)
    (charge_nn S P v L Y) (junction T S f g v hd hj hx hl hy e h p q)

end

/-! sec:packed. Acting on opposite tensor factors. -/
open Channel (Actor)
open Channel.Actor (pvm Opposite left right)
open BridgeJoin (event event_nn)

variable {A B C ι κ τ : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (l : Actor ι τ) (r : Actor κ τ) (M : Projectors A ι) (N : Projectors B κ)

/-- Measurements on opposite tensor factors commute. -/
lemma split_sides (h : Opposite l r) : Apart (l.pvm M) (r.pvm N) :=
  fun a b => h (M.E a) (N.E b)

/-- Tensor lifting respects grouping of outcomes. -/
lemma lift_group [DecidableEq C] (f : A → C) :
    group (l.pvm M) f = l.pvm (group M f) := by
  refine same_measure fun c => ?_
  simp only [pvm,group,BridgeHybrid.part,map_sum]
  refine sum_congr rfl fun a _ => ?_
  split <;> simp

/-- Tensor lifting preserves sign observables. -/
lemma lift_obs (f : A → Bool) : obs (l.pvm M) f = l.op (obs M f) := by
  simp only [obs,pvm,map_sum,map_smul]

/-- Tensor lifting commutes with conjugation by a sign. -/
lemma lift_reflect (f : A → Bool) (J : Projectors C ι) :
    reflect (l.pvm M) f (l.pvm J) = l.pvm (reflect M f J) := by
  refine same_measure fun c => ?_
  simp only [reflect,lift_obs]
  simp only [pvm,map_mul]

/-- Multiplying the two local actions gives the tensor product. -/
lemma tensor (a : Op ι) (b : Op κ) :
    (left κ).op a * (right ι).op b = a ⊗ₖ b := by
  change (a ⊗ₖ (1 : Op κ)) * ((1 : Op ι) ⊗ₖ b) = _
  rw [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

/-- A lifted comparison risk equals the bipartite event probability. -/
lemma played (v : ι × κ → ℂ) (loss : A → B → Bool) :
    risk ((left κ).pvm M) ((right ι).pvm N) v loss = event v M N loss := by
  rw [risk,sum_comm,event]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split
  · rw [mulVec_mulVec]
    simp only [pvm,tensor]
    exact BridgeWalsh.proj_sq M N (a,b) v
  exact rfl

/-- The reversed lifted comparison uses the transposed event. -/
lemma played_rev (v : ι × κ → ℂ) (loss : B → A → Bool) :
    risk ((right ι).pvm N) ((left κ).pvm M) v loss =
    event v M N (fun a b => loss b a) := by
  rw [risk_symm _ (split_sides _ _ M N Actor.apart).symm,played]

end MIPStar.GapFormal.ScalePrice.Passage
