import Connes.HalfGap.Base

/-! Dinur/paper/power.tex lem:expose. Resampling one coordinate of the
paired questions leaves the product expectation unchanged. -/
noncomputable section
namespace MIPStar.GapFormal
open Finset Function
variable {n : ℕ} {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- Probability of the entire tuple of pairs (lem:expose). -/
def prob (z : Sample n X Y) := ∏ i, G.μ (z i).1 (z i).2

/-- Expectation under the paired product law (lem:expose). -/
def expect (f : Sample n X Y → ℝ) := ∑ z, prob G z * f z

/-- Add two payoffs under the product expectation (lem:expose). -/
lemma expect_add (f g : Sample n X Y → ℝ) :
    expect G (fun z => f z + g z) = expect G f + expect G g := by
  simp only [expect,mul_add,sum_add_distrib]

/-- Subtract two payoffs under the product expectation (lem:expose). -/
lemma expect_sub (f g : Sample n X Y → ℝ) :
    expect G (fun z => f z - g z) = expect G f - expect G g := by
  simp only [expect,mul_sub,sum_sub_distrib]

/-- Factor a scalar out of the product expectation (lem:expose). -/
lemma expect_scale (r : ℝ) (f : Sample n X Y → ℝ) :
    expect G (fun z => r * f z) = r * expect G f := by
  simp only [expect,Finset.mul_sum,mul_left_comm r]

/-- Interchange product expectation with a finite sum (lem:expose). -/
lemma expect_sum {I : Type} [Fintype I] (f : Sample n X Y → I → ℝ) :
    expect G (fun z => ∑ i, f z i) = ∑ i, expect G (fun z => f z i) := by
  simp only [expect,Finset.mul_sum]
  rw [sum_comm]
variable [Fintype A] [Fintype B]

/-- Rewrite a string of pairs as the two questions of the powered game (lem:expose). -/
lemma expect_split (f : Sample n X Y → ℝ) :
    expect G f = ∑ x, ∑ y, (G.pow n).μ x y * f (fun i => (x i, y i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => Y)
  unfold expect
  rw [← Equiv.sum_comp e.symm (fun z => prob G z * f z),Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Game.μ_pow]
  rfl

/-- A constant payoff averages to itself under the normalized product law (lem:expose). -/
lemma expect_const (ht : G.total ≠ 0) (r : ℝ) :
    expect (n := n) G (fun _ => r) = r := by
  rw [expect_split]
  exact avg_const _ (by rw [Game.total_pow]; exact pow_ne_zero _ ht) _

/-- A pointwise inequality passes to the product expectation (lem:expose). -/
lemma expect_mono {f g : Sample n X Y → ℝ} (h : ∀ z, f z ≤ g z) :
    expect G f ≤ expect G g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z)
    (prod_nonneg fun _ _ => G.μ_nonneg _ _)

/-- Exchange one sampled question pair with a fresh pair (lem:expose). -/
private def exchange (i : Fin n) (v : Sample n X Y × X × Y) :=
  (update v.1 i v.2, v.1 i)

omit [Fintype X] [Fintype Y] in
/-- Exchanging twice restores both samples (lem:expose). -/
private lemma exchange_inv (i : Fin n) : Involutive (exchange (X := X) (Y := Y) i) := by
  rintro ⟨z,x,y⟩
  simp only [exchange,update_self,update_idem,update_eq_self]

omit [Fintype A] [Fintype B] in
/-- The exchange preserves the product weight (lem:expose). -/
private lemma exchange_prob (i : Fin n) (z : Sample n X Y) (v : X × Y) :
    prob G (update z i v) * G.μ (z i).1 (z i).2 = prob G z * G.μ v.1 v.2 := by
  have he : (∏ j ∈ univ.erase i, G.μ (update z i v j).1 (update z i v j).2) =
      ∏ j ∈ univ.erase i, G.μ (z j).1 (z j).2 := by
    exact prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  unfold prob
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => G.μ (z j).1 (z j).2)
    (mem_univ i),he,update_self]
  ring

/-- The exposure step uses the original joint law, including its dependence (lem:expose). -/
theorem resample (ht : G.total ≠ 0) (i : Fin n) (f : Sample n X Y → ℝ) :
    expect G (fun z => avg G (fun x y => f (update z i (x,y)))) = expect G f := by
  let H := fun v : Sample n X Y × X × Y => prob G v.1 * G.μ v.2.1 v.2.2 * f v.1
  have e := Equiv.sum_comp (Involutive.toPerm (exchange i) (exchange_inv i)) H
  have he (v : Sample n X Y × X × Y) :
      H ((Involutive.toPerm (exchange i) (exchange_inv i)) v) =
      prob G v.1 * G.μ v.2.1 v.2.2 * f (update v.1 i v.2) := by
    exact congrArg (· * f (update v.1 i v.2)) (exchange_prob G i v.1 v.2)
  simp only [he] at e
  simp only [H,Fintype.sum_prod_type] at e
  simp only [← Finset.sum_mul,← Finset.mul_sum,G.sum_μ ht,mul_one] at e
  simp only [expect,avg,Finset.mul_sum]
  simpa only [mul_assoc] using e

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, lem:expose. Replace one local question by the conditional
average given the opposite question. Only functions local on that coordinate are paired
with the changed effect. All tested questions can still be shared. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
set_option maxHeartbeats 800000
variable {n : ℕ} {X Y A B ι κ D : Type} {i j : Fin n}

/-- At this coordinate only the left input is used (lem:expose). -/
def LeftAt (i : Fin n) (f : Sample n X Y → D) : Prop :=
  ∀ z x y y', f (update z i (x,y)) = f (update z i (x,y'))

/-- At this coordinate only the right input is used (lem:expose). -/
def RightAt (i : Fin n) (f : Sample n X Y → D) : Prop :=
  ∀ z x x' y, f (update z i (x,y)) = f (update z i (x',y))
variable [Fintype X] [Fintype Y] (G : Game X Y A B)

/-- Retain the right question at i and average over the left one (lem:expose). -/
def eraseL [Nonempty X] (i : Fin n) (M : Sample n X Y → Op ι) (z : Sample n X Y) :=
  mix (leftLaw G (z i).2) (fun x => M (update z i (x,(z i).2)))

/-- Retain the left question at i and average over the right one (lem:expose). -/
def eraseR [Nonempty Y] (i : Fin n) (N : Sample n X Y → Op κ) (z : Sample n X Y) :=
  mix (rightLaw G (z i).1) (fun y => N (update z i ((z i).1,y)))
variable {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- Erasing another left coordinate preserves left dependence at the chosen position
(lem:expose). -/
lemma LeftAt.erase [Nonempty X] (h : LeftAt i M) (hne : i ≠ j) :
    LeftAt i (eraseL G j M) := by
  intro z x y y'
  simp only [eraseL, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)

/-- Erasing another right coordinate preserves right dependence at the chosen position
(lem:expose). -/
lemma RightAt.erase [Nonempty Y] (h : RightAt i N) (hne : i ≠ j) :
    RightAt i (eraseR G j N) := by
  intro z x x' y
  simp only [eraseR, update_of_ne hne.symm, update_comm hne]
  exact congrArg _ (funext fun _ => h _ _ _ _)
variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (ψ : ι × κ → ℂ)

/-- The shared mass of a pair of outcome effects, before summing over matching labels
(lem:expose). -/
def joint (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ) : ℝ :=
  expect G fun z => pair ψ (M z) (N z)

/-- Averaging the left effect given the right question preserves the joint mass (lem:expose). -/
lemma joint_eraseL [Nonempty X] (ht : G.total ≠ 0) (M : Sample n X Y → Op ι)
    (h : RightAt i N) : joint G ψ (eraseL G i M) N = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_left G (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseL, update_self, update_idem, pair_mix_l]
  apply congrArg (avg G)
  funext x y
  exact sum_congr rfl fun a _ => by rw [h z x a y]

/-- Averaging the right effect given the left question preserves the joint mass (lem:expose). -/
lemma joint_eraseR [Nonempty Y] (ht : G.total ≠ 0) (h : LeftAt i M)
    (N : Sample n X Y → Op κ) : joint G ψ M (eraseR G i N) = joint G ψ M N := by
  unfold joint
  rw [← resample G ht i, ← resample G ht i (fun z => pair ψ (M z) (N z))]
  apply congrArg (expect G)
  funext z
  rw [← reaverage_right G (fun x y => pair ψ (M (update z i (x,y))) (N (update z i (x,y))))]
  simp only [eraseR, update_self, update_idem, pair_mix_r]
  apply congrArg (avg G)
  funext x y
  exact sum_congr rfl fun b _ => by rw [h z x y b]

/-- One rejected cell of a fresh comparison, with effects indexed by its answers (lem:expose). -/
def miss (i : Fin n) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) :=
  expect G fun z => ∑ a, ∑ b, if G.V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (f b z)

/-- Erasing a different left coordinate preserves the chosen test loss (lem:expose). -/
lemma miss_eraseL [Nonempty X] (ht : G.total ≠ 0) (hne : j ≠ i)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) (h : ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => eraseL G j (e a)) f = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let N' := fun z : Sample n X Y => if G.V (z i).1 (z i).2 a b then 0 else f b z
  have hn : RightAt j N' := by
    intro z x x' y
    simp only [N', update_of_ne hne.symm, h b z x x' y]
  have he (M' : Sample n X Y → Op ι) :
      joint G ψ M' N' = expect G (fun z =>
        if G.V (z i).1 (z i).2 a b then 0 else pair ψ (M' z) (f b z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold N'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseL G ψ ht _ hn]

/-- Erasing a different right coordinate preserves the chosen test loss (lem:expose). -/
lemma miss_eraseR [Nonempty Y] (ht : G.total ≠ 0) (hne : j ≠ i)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ) (h : ∀ a, LeftAt j (e a)) :
    miss G ψ i e (fun b => eraseR G j (f b)) = miss G ψ i e f := by
  simp only [miss, expect_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  let M' := fun z : Sample n X Y => if G.V (z i).1 (z i).2 a b then 0 else e a z
  have hm : LeftAt j M' := by
    intro z x y y'
    simp only [M', update_of_ne hne.symm, h a z x y y']
  have he (N' : Sample n X Y → Op κ) :
      joint G ψ M' N' = expect G (fun z =>
        if G.V (z i).1 (z i).2 a b then 0 else pair ψ (e a z) (N' z)) := by
    unfold joint
    apply congrArg (expect G)
    funext z
    unfold M'
    split <;> simp [pair]
  rw [← he, ← he, joint_eraseR G ψ ht hm]

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, lem:expose. One step of the mixed flag telescope.
The two endpoints share all information except the exposed side at position i. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1200000
variable {n : ℕ} {X Y A B ι κ D : Type} {i : Fin n}

/-- Vary only the left question at a fixed coordinate (lem:expose). -/
def row (i : Fin n) (m : Sample n X Y → D) (z : Sample n X Y) (x : X) :=
  m (update z i (x,(z i).2))

/-- Vary only the right question at a fixed coordinate (lem:expose). -/
def col (i : Fin n) (m : Sample n X Y → D) (z : Sample n X Y) (y : Y) :=
  m (update z i ((z i).1,y))

/-- Left dependence reduces a pair update to its row (lem:expose). -/
lemma LeftAt.row_eq {m : Sample n X Y → D} (h : LeftAt i m) (z : Sample n X Y) (x : X) (y : Y) :
    m (update z i (x,y)) = row i m z x := h z x y _

/-- Right dependence reduces a pair update to its column (lem:expose). -/
lemma RightAt.col_eq {m : Sample n X Y → D} (h : RightAt i m) (z : Sample n X Y) (x : X) (y : Y) :
    m (update z i (x,y)) = col i m z y := h z x _ y
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {G : Game X Y A B} (ψ : ι × κ → ℂ)
  {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- Difference of the two signed entropies in lem:expose at one summary label. -/
def potential (G : Game X Y A B) (ψ : ι × κ → ℂ)
    (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ) :=
  joint G ψ (fun z => entropy (M z)) N - joint G ψ M (fun z => entropy (N z))

omit [Fintype X] [Fintype Y] in
/-- Applying entropy preserves left dependence (lem:expose). -/
lemma LeftAt.ent {M : Sample n X Y → Op ι} (h : LeftAt i M) :
    LeftAt i (fun z => entropy (M z)) := fun z x y y' => congrArg entropy (h z x y y')

omit [Fintype X] [Fintype Y] in
/-- Applying entropy preserves right dependence (lem:expose). -/
lemma RightAt.ent {N : Sample n X Y → Op κ} (h : RightAt i N) :
    RightAt i (fun z => entropy (N z)) := fun z x x' y => congrArg entropy (h z x x' y)
variable [Nonempty X] [Nonempty Y]

/-- One flag change pays both local costs from the potential difference (lem:expose). -/
lemma potential_step (ht : G.total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => leftCost G ψ (row i M z) (col i N z) +
      rightCost G ψ (row i M z) (col i N z)) =
    potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N := by
  unfold potential
  rw [joint_eraseR G ψ ht hL.ent, joint_eraseL G ψ ht _ hR.ent]
  have h (m : Sample n X Y → Op ι) (k : Sample n X Y → Op κ) :
      joint G ψ m k =
        expect G (fun z => avg G (fun x y => pair ψ (m (update z i (x,y)))
          (k (update z i (x,y))))) := (resample G ht i _).symm
  simp only [h, eraseL, eraseR, update_self, update_idem]
  simp only [hL.row_eq, hR.col_eq,
    leftCost, rightCost, expect_add, expect_sub]
  ring

omit [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y] in
/-- Average the row and column pairing to recover the original joint mass (lem:expose). -/
lemma joint_rows (ht : G.total ≠ 0) (hL : LeftAt i M) (hR : RightAt i N) :
    expect G (fun z => avg G (fun x y => pair ψ (row i M z x) (col i N z y))) = joint G ψ M N := by
  simpa only [hL.row_eq, hR.col_eq, joint] using
    resample G ht i (fun z => pair ψ (M z) (N z))

omit [DecidableEq ι] [DecidableEq κ] [Nonempty X] [Nonempty Y] in
/-- Average the fresh loss at one coordinate to recover its full sample loss (lem:expose). -/
lemma miss_rows (ht : G.total ≠ 0) (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b)) :
    expect G (fun z => fresh G ψ (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)) =
      miss G ψ i e f := by
  unfold miss
  rw [← resample G ht i (fun z => ∑ a, ∑ b, if G.V (z i).1 (z i).2 a b then 0
    else pair ψ (e a z) (f b z))]
  simp only [fresh, update_self, (he _).row_eq, (hf _).col_eq]
variable [Nonempty A] [Nonempty B]

/-- One tested summary and one untested coordinate. No conditioning on success occurs
(lem:expose). -/
theorem transition {ρ δ a : ℝ} (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (hL : LeftAt i M) (hR : RightAt i N)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (he : ∀ a, LeftAt i (e a)) (hf : ∀ b, RightAt i (f b))
    (ep : ∀ a z, 0 ≤ e a z) (fp : ∀ b z, 0 ≤ f b z)
    (et : ∀ z, ∑ a, e a z = M z) (ft : ∀ z, ∑ b, f b z = N z) :
    (1-ρ) * (a*(1-a)*δ * joint G ψ M N - (1-a)*miss G ψ i e f) ≤
      a * (potential G ψ M (eraseR G i N) - potential G ψ (eraseL G i M) N) := by
  have step := expect_mono G fun z : Sample n X Y =>
    branch_bound ht hq hd mc hr hu ha hb ψ (row i M z) (col i N z)
      (fun x a => row i (e a) z x) (fun y b => col i (f b) z y)
      (fun _ _ => ep _ _) (fun _ _ => fp _ _) (fun _ => et _) (fun _ => ft _)
  rw [expect_scale, expect_sub, expect_scale, expect_scale, expect_scale,
    potential_step ψ ht hL hR, joint_rows ψ ht hL hR, miss_rows ψ ht e f he hf] at step
  exact step

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, lem:expose. The first flag keeps all right questions of
the list, the last all left questions. Intermediate flags peel the list from its head. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset Function
open scoped MatrixOrder
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y]
  (G : Game X Y A B) {i : Fin n}

/-- Hide the left questions in a list by averaging the last position first (lem:expose). -/
def firstFlag [Nonempty X] (l : List (Fin n)) (M : Sample n X Y → Op ι) :=
  l.foldr (eraseL G) M

/-- Hide the right questions in a list by averaging the first position first (lem:expose). -/
def lastFlag [Nonempty Y] (l : List (Fin n)) (N : Sample n X Y → Op κ) :=
  l.foldl (fun H i => eraseR G i H) N
variable {M : Sample n X Y → Op ι} {N : Sample n X Y → Op κ}

/-- The initial flag keeps left dependence outside the erased list (lem:expose). -/
lemma LeftAt.first [Nonempty X] (l : List (Fin n)) (h : LeftAt i M) (hi : i ∉ l) :
    LeftAt i (firstFlag G l M) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (ih hi.2).erase G hi.1

/-- Erasing a left coordinate commutes with summing a refinement (lem:expose). -/
lemma erased_sumL [Nonempty X] [Fintype K]
    (i : Fin n) (m : K → Sample n X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample n X Y) : ∑ k, eraseL G i (m k) z = eraseL G i M z := by
  simp only [eraseL, mix_sum, h]

/-- Erasing a right coordinate commutes with summing a refinement (lem:expose). -/
lemma erased_sumR [Nonempty Y] [Fintype K]
    (i : Fin n) (m : K → Sample n X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample n X Y) : ∑ k, eraseR G i (m k) z = eraseR G i N z := by
  simp only [eraseR, mix_sum, h]

/-- The first flag preserves the sum of a refinement (lem:expose). -/
lemma first_sum [Nonempty X] [Fintype K] (l : List (Fin n))
    (m : K → Sample n X Y → Op ι) (h : ∀ z, ∑ k, m k z = M z)
    (z : Sample n X Y) : ∑ k, firstFlag G l (m k) z = firstFlag G l M z := by
  induction l generalizing z with
  | nil => exact h z
  | cons i l ih =>
    exact erased_sumL G i (fun k => firstFlag G l (m k)) ih z

/-- The last flag preserves the sum of a refinement (lem:expose). -/
lemma last_sum [Nonempty Y] [Fintype K] (l : List (Fin n))
    (m : K → Sample n X Y → Op κ) (h : ∀ z, ∑ k, m k z = N z)
    (z : Sample n X Y) : ∑ k, lastFlag G l (m k) z = lastFlag G l N z := by
  induction l generalizing m N with
  | nil => exact h z
  | cons i l ih =>
    exact ih (fun k => eraseR G i (m k)) (erased_sumR G i m h)

/-- The first flag preserves the identity effect (lem:expose). -/
lemma first_one [Nonempty X] [DecidableEq ι] (l : List (Fin n)) :
    firstFlag G l (fun _ => (1 : Op ι)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change eraseL G i (firstFlag G l _) = _
    rw [ih]
    funext z
    rw [eraseL, mix, ← sum_smul, leftLaw, posterior_total, one_smul]

/-- The last flag preserves the identity effect (lem:expose). -/
lemma last_one [Nonempty Y] [DecidableEq κ] (l : List (Fin n)) :
    lastFlag G l (fun _ => (1 : Op κ)) = fun _ => 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi : eraseR G i (fun _ => (1 : Op κ)) = fun _ => 1 := by
      funext z
      rw [eraseR, mix, ← sum_smul, rightLaw, posterior_total, one_smul]
    change lastFlag G l (eraseR G i _) = _
    rw [hi, ih]
variable [Fintype A] [Fintype B] [Fintype ι] [Fintype κ]

/-- A positive left effect stays positive at the first flag (lem:expose). -/
lemma first_pos [DecidableEq ι] [Nonempty X] (l : List (Fin n)) (h : ∀ z, 0 ≤ M z) :
    ∀ z, 0 ≤ firstFlag G l M z := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro z
    exact mix_nn (left_nn G _) _ fun _ => ih _

/-- Erasing a right coordinate preserves positivity (lem:expose). -/
lemma eraseR_pos [DecidableEq κ] [Nonempty Y] (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ eraseR G i N z := fun _ => mix_nn (right_nn G _) _ fun _ => h _

/-- A positive right effect stays positive at the last flag (lem:expose). -/
lemma last_pos [DecidableEq κ] [Nonempty Y] (l : List (Fin n)) (h : ∀ z, 0 ≤ N z) :
    ∀ z, 0 ≤ lastFlag G l N z := by
  induction l generalizing N with
  | nil => exact h
  | cons i l ih => exact ih (eraseR_pos G h)
variable (ψ : ι × κ → ℂ)

/-- The first flag preserves the average joint mass (lem:expose). -/
lemma joint_first [Nonempty X] (ht : G.total ≠ 0) (l : List (Fin n))
    (M : Sample n X Y → Op ι) (h : ∀ j ∈ l, RightAt j N) :
    joint G ψ (firstFlag G l M) N = joint G ψ M N := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact (joint_eraseL G ψ ht _ (h i (List.mem_cons_self ..))).trans
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- The last flag preserves the average joint mass (lem:expose). -/
lemma joint_last [Nonempty Y] (ht : G.total ≠ 0) (l : List (Fin n))
    (h : ∀ j ∈ l, LeftAt j M) (N : Sample n X Y → Op κ) :
    joint G ψ M (lastFlag G l N) = joint G ψ M N := by
  induction l generalizing N with
  | nil => rfl
  | cons i l ih =>
    exact (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) (eraseR G i N)).trans
      (joint_eraseR G ψ ht (h i (List.mem_cons_self ..)) N)

/-- The first flag preserves the loss at a position outside the list (lem:expose). -/
lemma miss_first [Nonempty X] (ht : G.total ≠ 0) (l : List (Fin n)) (hi : i ∉ l)
    (e : A → Sample n X Y → Op ι) (f : B → Sample n X Y → Op κ)
    (h : ∀ j ∈ l, ∀ b, RightAt j (f b)) :
    miss G ψ i (fun a => firstFlag G l (e a)) f = miss G ψ i e f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hi
    exact (miss_eraseL G ψ ht (Ne.symm hi.1) (fun a => firstFlag G l (e a)) f
      (h j (List.mem_cons_self ..))).trans
      (ih hi.2 fun k hk => h k (List.mem_cons_of_mem _ hk))

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, lem:expose. Mixed exposure without any symmetry
assumption on the repeated strategy or its marginals. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur.Bridge Finset
open scoped MatrixOrder
set_option maxHeartbeats 1600000
variable {n : ℕ} {X Y A B ι κ : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

/-- Sum the costs for one matched summary. The right effects change by conditional averaging in
the recursive call, which preserves every later single-position rejection (lem:expose). -/
theorem telescope {G : Game X Y A B} {ρ δ a : ℝ} (ht : G.total ≠ 0)
    (hq : G.qValue ≤ 1 - δ) (hd : 0 ≤ δ) (mc : Correlation G ρ)
    (hr : 0 ≤ ρ) (hu : ρ < 1) (ha : 0 < a) (hb : a ≤ 1)
    (ψ : ι × κ → ℂ) (l : List (Fin n)) (hl : l.Nodup)
    (M : Sample n X Y → Op ι) (N : Sample n X Y → Op κ)
    (e : Fin n → A → Sample n X Y → Op ι) (f : Fin n → B → Sample n X Y → Op κ)
    (hL : ∀ i ∈ l, LeftAt i M) (hR : ∀ i ∈ l, RightAt i N)
    (he : ∀ i ∈ l, ∀ j a, LeftAt i (e j a)) (hf : ∀ i ∈ l, ∀ j b, RightAt i (f j b))
    (ep : ∀ j a z, 0 ≤ e j a z) (fp : ∀ j b z, 0 ≤ f j b z)
    (et : ∀ j z, ∑ a, e j a z = M z) (ft : ∀ j z, ∑ b, f j b z = N z) :
    (1-ρ) * (a*(1-a)*δ * l.length * joint G ψ M N -
      (1-a) * ∑ i ∈ l.toFinset, miss G ψ i (e i) (f i)) ≤
    a * (potential G ψ M (lastFlag G l N) - potential G ψ (firstFlag G l M) N) := by
  induction l generalizing N f with
  | nil => simp [firstFlag, lastFlag]
  | cons i l ih =>
    obtain ⟨hi, hnd⟩ := List.nodup_cons.mp hl
    have hi' : i ∈ i :: l := List.mem_cons_self ..
    have mem (j) (h : j ∈ l) : j ∈ i :: l := List.mem_cons_of_mem _ h
    have ne (j) (h : j ∈ l) : j ≠ i := fun hj => hi (hj ▸ h)
    have h₁ := transition ψ ht hq hd mc hr hu ha hb
      ((hL i hi').first G l hi) (hR i hi')
      (fun x => firstFlag G l (e i x)) (f i)
      (fun x => (he i hi' i x).first G l hi) (hf i hi' i)
      (fun x => first_pos G l (ep i x)) (fp i)
      (first_sum G l (e i) (et i)) (ft i)
    rw [joint_first G ψ ht l M (fun j hj => hR j (mem j hj)),
      miss_first G ψ ht l hi (e i) (f i) (fun j hj => hf j (mem j hj) i)] at h₁
    have h₂ := ih hnd (eraseR G i N) (fun j b => eraseR G i (f j b))
      (fun j hj => hL j (mem j hj))
      (fun j hj => (hR j (mem j hj)).erase G (ne j hj))
      (fun j hj => he j (mem j hj))
      (fun j hj d b => (hf j (mem j hj) d b).erase G (ne j hj))
      (fun j b => eraseR_pos G (fp j b)) (fun j => erased_sumR G i (f j) (ft j))
    have hs : (∑ j ∈ l.toFinset, miss G ψ j (e j) (fun b => eraseR G i (f j b))) =
        ∑ j ∈ l.toFinset, miss G ψ j (e j) (f j) := by
      refine sum_congr rfl fun j hj => ?_
      exact miss_eraseR G ψ ht (Ne.symm (ne j (List.mem_toFinset.mp hj)))
        (e j) (f j) (he i hi' j)
    rw [joint_eraseR G ψ ht (hL i hi') N, hs] at h₂
    rw [List.length_cons, Nat.cast_succ, List.toFinset_cons,
      sum_insert (show i ∉ l.toFinset by simpa using hi)]
    change _ ≤ a * (potential G ψ M (lastFlag G l (eraseR G i N)) -
      potential G ψ (eraseL G i (firstFlag G l M)) N)
    linarith only [h₁, h₂]

end MIPStar.GapFormal
end

/-! Dinur/paper/power.tex, lem:expose. Endpoint entropy bounds under matching.
The single tangent at p works for every label, including those of zero mass. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin Finset
open scoped MatrixOrder
set_option maxHeartbeats 1000000
variable {n : ℕ} {X Y A B ι κ K : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype K]
  (G : Game X Y A B) (ψ : ι × κ → ℂ)
  (M : K → Sample n X Y → Op ι) (N : K → Sample n X Y → Op κ)

/-- Summing the matched trace-functional weights uses only one side of the matching (lem:expose). -/
lemma marginal_r (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hN : ∀ z, ∑ k, N k z = 1) :
    ∑ k, joint G ψ (fun _ => 1) (N k) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ 1 (N k z))]
  simp_rw [← pair_sum_r, hN, pair_one, hψ, expect_const G ht]

/-- Summing the left label masses gives the full unit mass (lem:expose). -/
lemma marginal_l (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (hM : ∀ z, ∑ k, M k z = 1) :
    ∑ k, joint G ψ (M k) (fun _ => 1) = 1 := by
  unfold joint
  rw [← expect_sum G (fun z k => pair ψ (M k z) 1)]
  simp_rw [← pair_sum_l, hM, pair_one, hψ, expect_const G ht]

/-- Bound the left entropy potential between the common tangent value and zero (lem:expose). -/
lemma potential_left (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, joint G ψ (fun z => entropy (M k z)) (N k)) ∈ Set.Icc (p * Real.log p) 0 := by
  constructor
  · have h (k : K) :
        (Real.log p + 1) * joint G ψ (M k) (N k) - p * joint G ψ (fun _ => 1) (N k) ≤
        joint G ψ (fun z => entropy (M k z)) (N k) := by
      unfold joint
      rw [← expect_scale, ← expect_scale G p, ← expect_sub]
      apply expect_mono
      intro z
      simpa only [pair_sub_l, pair_smul_l] using
        pair_le_l ψ (entropy_tangent (mp k z) hp) (np k z)
    have hh := sum_le_sum (s := univ) fun k _ => h k
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass,
      marginal_r G ψ N ht hψ hN] at hh
    linarith only [hh]
  · apply sum_nonpos
    intro k _
    have h (z : Sample n X Y) : M k z ≤ 1 :=
      (single_le_sum (f := fun j => M j z) (fun j _ => mp j z) (mem_univ k)).trans_eq (hM z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_l ψ (entropy_nonpos (mp k z) (h z)) (np k z)).trans_eq (by simp [pair])

/-- Bound the right entropy potential between the common tangent value and zero (lem:expose). -/
lemma potential_right (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, joint G ψ (M k) (fun z => entropy (N k z))) ∈ Set.Icc (p * Real.log p) 0 := by
  constructor
  · have h (k : K) :
        (Real.log p + 1) * joint G ψ (M k) (N k) - p * joint G ψ (M k) (fun _ => 1) ≤
        joint G ψ (M k) (fun z => entropy (N k z)) := by
      unfold joint
      rw [← expect_scale, ← expect_scale G p, ← expect_sub]
      apply expect_mono
      intro z
      simpa only [pair_sub_r, pair_smul_r] using
        pair_le_r ψ (mp k z) (entropy_tangent (np k z) hp)
    have hh := sum_le_sum (s := univ) fun k _ => h k
    rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmass,
      marginal_l G ψ M ht hψ hM] at hh
    linarith only [hh]
  · apply sum_nonpos
    intro k _
    have h (z : Sample n X Y) : N k z ≤ 1 :=
      (single_le_sum (f := fun j => N j z) (fun j _ => np j z) (mem_univ k)).trans_eq (hN z)
    unfold joint
    apply le_trans _ (expect_const G (n := n) ht 0).le
    apply expect_mono
    intro z
    exact (pair_le_r ψ (mp k z) (entropy_nonpos (np k z) (h z))).trans_eq (by simp [pair])

/-- All matched potential differences lie between p log p and its negative (lem:expose). -/
theorem potential_bounds (ht : G.total ≠ 0) (hψ : BridgeJoin.sq ψ = 1)
    (mp : ∀ k z, 0 ≤ M k z) (np : ∀ k z, 0 ≤ N k z)
    (hM : ∀ z, ∑ k, M k z = 1) (hN : ∀ z, ∑ k, N k z = 1)
    {p : ℝ} (hp : 0 < p) (hmass : ∑ k, joint G ψ (M k) (N k) = p) :
    (∑ k, potential G ψ (M k) (N k)) ∈ Set.Icc (p * Real.log p) (-(p * Real.log p)) := by
  obtain ⟨h₁,h₂⟩ := potential_left G ψ M N ht hψ mp np hM hN hp hmass
  obtain ⟨h₃,h₄⟩ := potential_right G ψ M N ht hψ mp np hM hN hp hmass
  unfold potential
  rw [sum_sub_distrib]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end MIPStar.GapFormal
end
