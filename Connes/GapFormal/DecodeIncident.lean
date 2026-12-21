import Connes.GapFormal.DecodePad

/-! costrank.tex. Normalization, means and vector variance (sec:directions). -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice
open Signal Image Moving Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Connes.Dinur.BridgeWalsh Connes.Dinur.BridgeHybrid Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
local notation "N₂" => BridgeJoin.sq
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 4096
open scoped Classical

namespace Grove
open HS Channel Wire Leakage Real

variable {A B F ι κ : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype ι] [Fintype κ]

namespace Decode
open Curve Bill

section
variable (p : Draw A) (u : A → B → ℝ)

/-- Pointwise mean of a finite array of vectors. -/
def meanV (j : B) := p.E fun i => u i j

/-- Each probability weight is at most one. -/
lemma weight_max (i : A) : p.w i ≤ 1 :=
  (single_le_sum (f:=p.w) (fun j _ => p.pos j) (mem_univ i)).trans p.total.le

/-- The collision mass of a probability distribution is at most one. -/
lemma mass_cap : mass p.w ≤ 1 := by
  refine le_trans (sum_le_sum ?_) p.total.le
  intro i _
  rw [pow_two]
  exact mul_le_of_le_one_right (p.pos i) (weight_max p i)

/-- Average the first vector inside the inner product. -/
lemma avg_inner (g : B → ℝ) :
    p.E (fun i => inner (u i) g) = inner (meanV p u) g := by
  simp only [meanV,inner,p.sum,p.scale']

/-- Average the second vector inside the inner product. -/
lemma inner_avg (g : B → ℝ) :
    p.E (fun i => inner g (u i)) = inner g (meanV p u) := by
  simp only [meanV,inner,p.sum,p.scale]

/-- Compute mean squared distance from the componentwise mean. -/
lemma avg_dist :
    p.E (fun i => dist (u i) (meanV p u)) = p.E (fun i => mass (u i))-mass (meanV p u) := by
  simp only [dist,mass,meanV,p.sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => dist_moment p (fun i => u i j)

omit [Fintype A] in
/-- Squared distance is nonnegative. -/
lemma dist_pos (f g : B → ℝ) : 0 ≤ dist f g := sum_nonneg fun _ _ => sq_nonneg _

/-- Squared mass of a mean is at most the mean squared mass. -/
lemma avg_mass : mass (meanV p u) ≤ p.E fun i => mass (u i) := by
  rw [← sub_nonneg,← avg_dist]
  exact p.nn fun i => dist_pos _ _

end

/-! Mass under deterministic observation (sec:directions). -/
section
variable (p : Draw B) (φ : B → A)

/-- The expected indicator of an observed atom is its image probability. -/
lemma atom_mean (a : A) : p.E (fun i => if φ i = a then 1 else 0) = (p.map φ).w a := by
  simp only [Draw.E,Draw.map,Signal.push,mul_ite,mul_one,mul_zero]

omit [Fintype A] in
/-- The expected indicator of an atom is its original probability. -/
lemma atom_self (i : B) : p.E (fun j => if j = i then 1 else 0) = p.w i := by
  simp [Draw.E]

/-- A single input atom is no larger than its image atom. -/
lemma atom_le (i : B) : p.w i ≤ (p.map φ).w (φ i) := by
  rw [← atom_mean,← atom_self p i]
  apply p.mono
  intro j
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h]; split <;> norm_num

omit [Fintype A] in
/-- Expected weight of a sampled atom is the collision mass. -/
lemma atom_mass : p.E p.w = mass p.w := by simp only [Draw.E,mass,pow_two]

/-- Compute image collision mass by sampling an original atom. -/
lemma map_mass : mass (p.map φ).w = p.E (fun i => (p.map φ).w (φ i)) := by
  rw [← atom_mass,p.map_E]

/-- A deterministic observation cannot decrease collision mass. -/
lemma excess_pos : 0 ≤ mass (p.map φ).w - mass p.w := by
  rw [map_mass,← atom_mass p]
  exact sub_nonneg.mpr (p.mono (atom_le p φ))

end

/-! Collision error for a random observation of a report (sec:directions). -/
section
variable (p : Draw B) (q : Draw ι) (φ : ι → B → A) {d : ℝ}

/-- Bound the average weight in the observed fiber of an input atom. -/
lemma random_fibre (h : HS.Collision q φ d) (i : B) :
    q.E (fun t => (p.map (φ t)).w (φ t i)) ≤ d + (1-d)*p.w i := by
  simp only [← atom_mean,q.flip p]
  have k (j : B) : q.E (fun t => if φ t j = φ t i then 1 else 0) ≤
      d+(1-d)*(if j = i then 1 else 0) := by
    by_cases e : j = i
    · simp only [e,ite_true,q.const,mul_one]; linarith
    · simpa only [if_neg e,mul_zero,add_zero] using h j i e
  simpa only [p.add,p.scale,p.const,atom_self] using p.mono k

/-- Control the gain in collision mass by the pairwise collision bound. -/
theorem random_excess (h : HS.Collision q φ d) :
    q.E (fun t => mass (p.map (φ t)).w) - mass p.w ≤ d*(1-mass p.w) := by
  have k := p.mono (random_fibre p q φ h)
  simp only [p.add,p.scale,p.const,atom_mass] at k
  simp only [map_mass,q.flip p]
  linarith only [k]

/-- The mean sorted image retains the squared mass of the original law. -/
theorem random_sorted :
    mass p.w ≤ mass (meanV q (fun t => down (left B (p.map (φ t)).w))) := by
  have k := q.mono (fun t => sorted_map p (φ t))
  rw [q.const,avg_inner] at k
  have u := dist_pos (meanV q (fun t => down (left B (p.map (φ t)).w)))
    (down (right (A:=A) p.w))
  rw [dist_eq,down_mass,right_mass] at u
  linarith only [k,u]

end

/-! costrank.tex, excess paid within the particular class matching the mode (sec:directions). -/
section
variable (p : Draw B) (φ : B → A) (a : A) {r : ℝ}

/-- Charge the excess mass within one fiber to the full collision excess. -/
lemma class_cost (h : ∀ i, φ i = a → p.w i ≤ r) :
    (p.map φ).w a * ((p.map φ).w a-r) ≤ mass (p.map φ).w-mass p.w := by
  have k (i : B) : (if φ i = a then 1 else 0)*((p.map φ).w a-r) ≤
      (p.map φ).w (φ i)-p.w i := by
    by_cases u : φ i = a
    · rw [if_pos u,one_mul,u]
      exact sub_le_sub_left (h i u) _
    · rw [if_neg u,zero_mul]
      exact sub_nonneg.mpr (atom_le p φ i)
  simpa only [p.scale',atom_mean,p.sub,atom_mass,← map_mass] using p.mono k

/-- Bound the observed atom by its largest contributing weight and root excess. -/
lemma class_bound (hr : 0 ≤ r) (h : ∀ i, φ i = a → p.w i ≤ r) :
    (p.map φ).w a ≤ r+√(mass (p.map φ).w-mass p.w) := by
  rcases le_total ((p.map φ).w a) r with k|k
  · exact k.trans (le_add_of_nonneg_right (sqrt_nonneg _))
  rw [add_comm,← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  linarith only [class_cost p φ a h,mul_nonneg (sub_nonneg.mpr k) hr]

omit [Fintype A] in
/-- The average of square roots is bounded by the square root of the average. -/
lemma avg_root (f : B → ℝ) (h : ∀ i, 0 ≤ f i) :
    p.E (fun i => √(f i)) ≤ √(p.E f) := by
  have k := sub_nonneg.mp (variance_pos p (fun i => √(f i)))
  apply Real.le_sqrt_of_sq_le
  simpa only [Real.sq_sqrt (h _)] using k

end

/-! Nearest legal report and agreement of a mixture (sec:directions). -/
section
variable [Nontrivial B] (q : Draw ι) (φ : ι → B → A) (f : ι → A) (p : Draw B)

section

/-- Agreement of a fixed report with the desired values. -/
def agrees (b : B) := q.E fun i => if φ i b = f i then 1 else 0

/-- Select a legal report of greatest agreement. -/
def closest := champion (agrees q φ f)
/-- Best attainable agreement with the chosen values. -/
def best := agrees q φ f (closest q φ f)
/-- Mean probability that a sampled report gives the chosen value. -/
def home := q.E fun i => (p.map (φ i)).w (f i)

omit [Fintype A] in
/-- Agreement of any report is bounded by the best agreement. -/
lemma agrees_le (b : B) : agrees q φ f b ≤ best q φ f :=
  peak (agrees q φ f) b

omit [Fintype A] in
/-- Best agreement is at most one. -/
lemma best_cap : best q φ f ≤ 1 := by
  unfold best agrees
  refine le_trans (q.mono ?_) (q.const 1).le
  intro i
  split <;> norm_num

omit [Fintype A] in
/-- Best agreement is nonnegative. -/
lemma best_pos : 0 ≤ best q φ f := by
  unfold best agrees
  apply q.nn
  intro i
  split <;> norm_num

/-- Randomizing the report cannot improve best agreement. -/
lemma home_le : home q φ f p ≤ best q φ f := by
  simp only [home,← atom_mean,q.flip p]
  exact (p.mono (agrees_le q φ f)).trans (p.const _).le

/-- Largest probability of a report. -/
def top (p : Draw B) := p.w (champion p.w)
/-- Second largest probability of a report. -/
def second (p : Draw B) := p.w (runner p.w)

/-- The largest probability dominates the second. -/
lemma top_ge : second p ≤ top p := desc p.w (before B).le

/-- The second probability is at most one half. -/
lemma second_cap : second p ≤ 1/2 := by
  have k : top p + second p ≤ 1 := (pair_le p.w p.pos (ranked p.w)).trans p.total.le
  linarith only [top_ge p,k]

end

/-! Bound the value at f by the two largest report weights (sec:directions). -/
section

/-- Collision gain from a particular observation. -/
def extra (i : ι) := mass (p.map (φ i)).w - mass p.w
/-- Average collision gain over observations. -/
def delta := q.E (extra φ p)

/-- Use the leading weight on a hit and the second weight elsewhere. -/
def tier (i : ι) := second p + (top p-second p)*
  (if φ i (champion p.w) = f i then 1 else 0)

omit [Fintype ι] in
/-- Bound the mass at a specified value by the applicable weight and root excess. -/
lemma home_local (i : ι) :
    (p.map (φ i)).w (f i) ≤ tier φ f p i + √(extra φ p i) := by
  apply class_bound
  · exact add_nonneg (p.pos _) (mul_nonneg (sub_nonneg.mpr (top_ge p))
      (by split <;> norm_num))
  · intro j hj
    unfold tier
    by_cases g : φ i (champion p.w) = f i
    · rw [if_pos g,mul_one,add_sub_cancel]
      exact peak p.w j
    · rw [if_neg g,mul_zero,add_zero]
      exact next_peak p.w (fun w => g ((congrArg (φ i) w.symm).trans hj))

/-- Average the bound in terms of the top two weights and best agreement. -/
theorem home_cost :
    home q φ f p ≤ top p * best q φ f + second p * (1-best q φ f) + √(delta q φ p) := by
  have k := q.mono (home_local φ f p)
  rw [q.add] at k
  have i : q.E (tier φ f p) ≤ top p * best q φ f + second p * (1-best q φ f) := by
    have h := mul_le_mul_of_nonneg_left (agrees_le q φ f (champion p.w))
      (sub_nonneg.mpr (top_ge p))
    unfold tier
    rw [q.add,q.scale,q.const]
    unfold agrees at h
    linarith only [h]
  exact k.trans (add_le_add i (avg_root q (extra φ p) (fun j => excess_pos p (φ j))))

end

/-! The first and second report weights survive in the mean ranks (sec:directions). -/

/-- Embed two distinct right-hand outcomes in the enlarged alphabet. -/
scoped instance sum_size (X Y : Type) [Nontrivial Y] : Nontrivial (X ⊕ Y) := by
  obtain ⟨x,y,h⟩ := exists_pair_ne Y
  exact ⟨Sum.inr x,Sum.inr y,fun k => h (Sum.inr.inj k)⟩

/-- Sorted padded law for a single observation. -/
def profile (i : ι) := down (left B (p.map (φ i)).w)
/-- Mean sorted observation law. -/
def row := meanV q (profile φ p)

/-- The leading report mass survives in the average first rank. -/
lemma leader : top p ≤ row q φ p (one (A ⊕ B)) := by
  rw [← q.const (top p)]
  exact q.mono fun i => (atom_le p (φ i) (champion p.w)).trans
    (peak (left B (p.map (φ i)).w) (Sum.inl (φ i (champion p.w))))

/-- The second report mass survives up to the collision discount. -/
lemma deputy {d : ℝ} (h : HS.Collision q φ d) :
    (1-d)*second p ≤ row q φ p (two (A ⊕ B)) := by
  let a := champion p.w
  let b := runner p.w
  have k (i : ι) : (1-(if φ i a = φ i b then 1 else 0))*second p ≤
      profile φ p i (two (A ⊕ B)) := by
    let g := left B (p.map (φ i)).w
    by_cases e : φ i a = φ i b
    · rw [if_pos e,sub_self,zero_mul]
      change 0 ≤ g (order g (two (A ⊕ B)))
      cases order g (two (A ⊕ B)) with
      | inl x => exact (p.map (φ i)).pos x
      | inr y => exact le_rfl
    rw [if_neg e,sub_zero,one_mul]
    exact two_peak g (i:=Sum.inl (φ i a)) (j:=Sum.inl (φ i b))
      (fun r => e (Sum.inl.inj r)) ((top_ge p).trans (atom_le p (φ i) a))
      (atom_le p (φ i) b)
  have u := q.mono k
  rw [q.scale',q.sub,q.const] at u
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (h a b (ranked p.w)) _)
    (show 0 ≤ second p from p.pos _)).trans u

end

/-! Sorted distributions and first two coordinates (sec:directions). -/
section

/-- Normalized decreasing masses on a common alphabet. -/
structure Shape (v : Rank A → ℝ) : Prop where
  pos : ∀ i, 0 ≤ v i
  total : ∑ i, v i = 1
  anti : Antitone v

/-- Sorting a padded law gives a decreasing probability vector. -/
lemma shape_left (B : Type) [Fintype B] (p : Draw A) : Shape (down (left B p.w)) := by
  refine ⟨fun i => ?_,by rw [down_sum,left_sum,p.total],desc _⟩
  unfold down
  cases order (left B p.w) i with
  | inl x => exact p.pos x
  | inr _ => exact le_rfl

/-- A mean of decreasing probability vectors has the same properties. -/
lemma shape_mean (p : Draw B) {u : B → Rank A → ℝ} (h : ∀ i, Shape (u i)) :
    Shape (meanV p u) := by
  refine ⟨fun j => p.nn fun i => (h i).pos j,?_,fun i j k =>
    p.mono fun a => (h a).anti k⟩
  unfold meanV
  rw [← p.sum u]
  simp only [(h _).total,p.const]

variable [Nontrivial A] {z : Rank A → ℝ}

/-- Difference of the first two ranks. -/
def spread (z : Rank A → ℝ) := z (one A)-z (two A)
/-- Mass outside the first two ranks. -/
def rest (z : Rank A → ℝ) := 1-z (one A)-z (two A)

/-- The leading gap is nonnegative. -/
lemma Shape.bp (h : Shape z) : 0 ≤ spread z := sub_nonneg.mpr (h.anti (before A).le)

/-- The remaining mass is nonnegative. -/
lemma Shape.lp (h : Shape z) : 0 ≤ rest z := by
  have k := (pair_le z h.pos (before A).ne).trans h.total.le
  unfold rest
  linarith only [k]

/-- The gap and remaining mass sum to at most one. -/
lemma Shape.lu (h : Shape z) : rest z ≤ 1-spread z := by
  unfold rest spread
  linarith only [h.pos (two A)]

end

/-! Both line estimates for w with the same s (sec:directions). -/
section
variable [Nontrivial B] (q : Draw ι) (φ : ι → B → A) (f : ι → A) (p : Draw B)

/-- Center agreement and add the mass outside the first two ranks. -/
def signedHit := 2*home q φ f p-1+rest (row q φ p)
/-- Centered agreement of the closest report. -/
def affinity := 2*best q φ f-1

omit [Nontrivial B] in
/-- The average rank vector is a decreasing probability vector. -/
lemma row_shape : Shape (row q φ p) :=
  shape_mean q (fun i => shape_left B (p.map (φ i)))

/-- Control the centered hit by best agreement and remaining mass. -/
lemma alt1 : signedHit q φ f p ≤ affinity q φ f + rest (row q φ p) := by
  unfold signedHit affinity
  linarith only [home_le q φ f p]

/-- Control the centered hit by the rank gap with a collision allowance. -/
theorem alt2 {d : ℝ} (hd : 0 ≤ d) (h : HS.Collision q φ d) :
    signedHit q φ f p ≤ spread (row q φ p)*affinity q φ f + (d+2*√(delta q φ p)) := by
  have a := best_pos q φ f
  have b := sub_nonneg.mpr (best_cap q φ f)
  have k := mul_le_mul_of_nonneg_right (leader q φ p) a
  have g := mul_le_mul_of_nonneg_right (deputy q φ p h) b
  have s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
    (show 0 ≤ second p from p.pos _) (sub_le_self 1 a)) hd
  unfold signedHit rest spread affinity
  linarith only [home_cost q φ f p,k,g,s,mul_le_mul_of_nonneg_left (second_cap p) hd]

end

/-! costrank.tex, eq:rank. Flatten the largest mass to the second. -/
section
variable [Nontrivial A]
variable (z : Rank A → ℝ)

/-- Reduce the first entry to the value of the second. -/
def flat (i : Rank A) := z i - if i = one A then spread z else 0

/-- The first entry after flattening is the former second entry. -/
lemma flat_head : flat z (one A) = z (two A) := by
  simp only [flat,ite_true,spread,sub_sub_cancel]

/-- Every flattened entry is at most the original second entry. -/
lemma flat_le (h : Shape z) (i : Rank A) : flat z i ≤ z (two A) := by
  by_cases e : i = one A
  · rw [e,flat_head]
  rw [flat,if_neg e,sub_zero]
  exact h.anti (second_le e)

/-- Flattening preserves decreasing order. -/
lemma flat_desc (h : Shape z) : Antitone (flat z) := by
  intro i j k
  by_cases e : i = one A
  · rw [e,flat_head]
    exact flat_le z h j
  have u : j ≠ one A := ne_of_gt ((lt_of_le_of_ne (first_le i) (Ne.symm e)).trans_le k)
  rw [flat,flat,if_neg e,if_neg u,sub_zero,sub_zero]
  exact h.anti k

/-- Compute the inner product lost in flattening the leading coordinate. -/
lemma flat_inner (v : Rank A → ℝ) :
    inner v (flat z) = inner v z - v (one A)*spread z := by
  simp [inner,flat,mul_sub,mul_ite,sum_sub_distrib]

omit [Nontrivial A] in
/-- Self pairing is squared mass. -/
lemma inner_self (u : A → ℝ) : inner u u = mass u := by simp only [inner,mass,pow_two]

/-- Bound squared mass using the first gap and remaining mass. -/
lemma shape_mass (h : Shape z) :
    2*mass z ≤ 1+(spread z)^2-(1+spread z)*rest z := by
  have k : inner z (flat z) ≤ z (two A) := by
    have e := sum_le_sum (s:=univ) fun i _ =>
      mul_le_mul_of_nonneg_left (flat_le z h i) (h.pos i)
    rw [← Finset.sum_mul,h.total,one_mul] at e
    exact e
  rw [flat_inner,inner_self] at k
  unfold spread at k
  unfold spread rest
  linarith only [k]

end

/-! Rearrangement with the flattened reference vector. -/
section
variable (p : Draw B) (v : B → A → ℝ)

omit [Fintype B] in
/-- The scalar inner product is symmetric. -/
lemma inner_flip (f g : A → ℝ) : inner f g = inner g f := by simp only [inner,mul_comm]

/-- A decreasing vector pairs better with the mean of the sorted observations. -/
theorem major (z : Rank A → ℝ) (h : Antitone z) :
    inner (down (meanV p v)) z ≤ p.E fun i => inner (down (v i)) z := by
  have k := p.mono fun i => down_pair (v i) h (order (meanV p v))
  simp only [p.sum,p.scale] at k
  rw [inner_flip]
  simp only [fun i => inner_flip (down (v i)) z]
  exact k

variable [Nontrivial A] (u z : Rank A → ℝ)

/-- Retain the first-coordinate loss when testing a majorization inequality. -/
lemma flat_bound (k : inner u (flat z) ≤ inner z (flat z)) :
    inner u z ≤ mass z - spread z*(z (one A)-u (one A)) := by
  simp only [flat_inner,inner_self] at k
  linarith only [k]

end

/-! Keep two coordinates of between-line variance. -/
section
variable [Nontrivial A]

/-- Control the squared changes of the leading gap and remainder by twice the distance. -/
lemma keep_two (u v : Rank A → ℝ) :
    (spread u-spread v)^2+(rest u-rest v)^2 ≤ 2*dist u v := by
  have k := pair_le (fun i => (u i - v i)^2) (fun _ => sq_nonneg _) (before A).ne
  unfold spread rest dist
  linarith only [k]

variable (p : Draw B) (v : B → Rank A → ℝ)

/-- Taking the first gap commutes with averaging. -/
lemma spread_mean : spread (meanV p v) = p.E fun i => spread (v i) := by
  simp only [spread,p.sub,meanV]

/-- Taking the remaining mass commutes with averaging. -/
lemma rest_mean : rest (meanV p v) = p.E fun i => rest (v i) := by
  simp only [rest,p.sub,p.const,meanV]

/-- Keep the variances of both rank statistics in the second moment inequality. -/
theorem moment_pair : 2*p.E (fun i => mass (v i)) ≥
    2*mass (meanV p v)+(p.E (fun i => (spread (v i))^2)-(spread (meanV p v))^2) +
    (p.E (fun i => (rest (v i))^2)-(rest (meanV p v))^2) := by
  have k := p.mono fun i => keep_two (v i) (meanV p v)
  rw [p.add,p.scale,avg_dist,spread_mean,rest_mean,
    dist_moment p (fun i => spread (v i)),dist_moment p (fun i => rest (v i))] at k
  rw [spread_mean,rest_mean]
  linarith only [k]

end

/-! costrank.tex and costdirections.tex. Orientations of a uniform incidence (sec:directions). -/
variable [Field F]
local notation "Pts" => (Draw.uniform (Point F))
local notation "Lns" => (Draw.uniform (Line F))
local notation "Par" => (Draw.uniform F)

/-- Identity chart for the scalar decoding argument. -/
def chartId (F : Type) [Field F] : Chart F := LinearEquiv.refl F (Point F)

/-- Express a uniform point and direction by a uniform line and parameter. -/
lemma incident (g : Point F → Line F → ℝ) :
    (Pts).E (fun x => (Par).E fun s => g x (name x s)) =
      (Lns).E fun w => (Par).E fun t => g (run w t) w := by
  have k := through_E (chartId F) g
  simp only [through,Draw.map_E] at k
  exact k

/-- Rotate a point and direction average into a line and parameter average. -/
lemma rotate (g : Line F → F → ℝ) :
    (Pts).E (fun x => (Par).E fun s => g (name x s) (x 0)) =
      (Lns).E fun w => (Par).E (g w) := by
  simpa only [param] using incident (fun x w => g w (x 0))

/-- Uniform line evaluation gives a uniform point. -/
lemma on_point (g : Point F → ℝ) :
    (Lns).E (fun w => (Par).E fun t => g (run w t)) = (Pts).E g := by
  simpa only [Draw.const] using (incident (fun x (_ : Line F) => g x)).symm

/-- Average a function over lines through one point. -/
def across (g : Line F → ℝ) (x : Point F) := (Par).E fun s => g (name x s)

/-- Averaging incident line means gives the uniform line mean. -/
lemma across_mean (g : Line F → ℝ) : (Pts).E (across g) = (Lns).E g := by
  simpa only [across,Draw.const] using incident (fun _ w => g w)

/-- Control variation of incident averages by the line variance. -/
theorem across_var [CharP F 2] (q : Fintype.card F = 2^18) (g : Line F → ℝ) :
    Moving.variance (Pts) (across g) ≤ W.s₀*Moving.variance (Lns) g := by
  have e : across g = atPoint (chartId F) g := by
    funext x
    unfold atPoint through
    rw [Draw.map_E]
    rfl
  rw [e]
  exact line_bound _ q _

end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
