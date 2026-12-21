import Connes.GapFormal.QuadScreen

/-! costpower.tex eq:quadratic. Expectations over the original full play. -/
noncomputable section
namespace MIPStar.GapFormal.Power
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

section
variable {D T O H X Y A B I J L R : Type}

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : Game X Y A B} {x : I → D → X} {y : J → D → Y}
  (S : QStrategy I J (D → A) (D → B) ι κ)
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J

/-- Full question and answer expectation. -/
def weigh (f : I → J → (D → A) → (D → B) → ℝ) :=
  (UI).E fun i => (UJ).E fun j => ∑ a, ∑ b, f i j a b * S.corr i j a b

/-- Test any statistic of the Boolean profile. -/
def sample (G : Game X Y A B) (x : I → D → X) (y : J → D → Y) (f : (D → Bool) → ℝ) :=
  weigh S fun i j a b => f (profile G x y i j a b)

/-- The sampled score is monotone in the payoff on win patterns. -/
lemma mono {f g : (D → Bool) → ℝ} (h : ∀ b, f b ≤ g b) :
    sample S G x y f ≤ sample S G x y g :=
  (UI).mono fun i => (UJ).mono fun j => sum_le_sum fun a _ => sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_right (h _) (S.corr_isProb.nonneg i j a b)

/-- Exchange a finite expectation with the sampled play. -/
lemma avg_sample [Fintype H] (p : Draw H) (f : H → (D → Bool) → ℝ) :
    p.E (fun h => sample S G x y (f h)) = sample S G x y (fun b => p.E fun h => f h b) := by
  unfold sample weigh
  rw [p.flip]
  refine (UI).cong fun i => ?_
  rw [p.flip]
  simp only [Draw.sum,Draw.scale']

/-- Compute the sample of a scaled complement. -/
lemma charge (c : ℝ) (f : (D → Bool) → ℝ) :
    sample S G x y (fun b => c*(1-f b)) = c*(1-sample S G x y f) := by
  simp only [sample,weigh,mul_assoc,sub_mul,one_mul,← Finset.mul_sum,sum_sub_distrib,
    S.corr_isProb.sum_eq_one,Draw.scale,Draw.sub,Draw.const]

/-- All-site success implies success on the inspected positions. -/
theorem pass_le (G : Game X Y A B) (x : I → D → X) (y : J → D → Y) (s : T → D) :
    (game G x y).winProb S.corr ≤ sample S G x y (hit s) := by
  have e : (game G x y).winProb S.corr =
      sample S G x y (hit (id : D → D)) := by
    change avg (game G x y) (fun i j => ∑ a, ∑ b, if (game G x y).V i j a b then
      S.corr i j a b else 0) = _
    have g : Free (game G x y) := uniform _
    rw [g.avg]
    simp only [game,freeGame,sample,weigh,hit,id_eq,decide_eq_true_eq,ite_mul,one_mul,zero_mul]
  rw [e]
  apply mono
  intro b
  unfold hit
  split
  · rename_i h
    simp only [id_eq] at h
    rw [if_pos (fun t => h (s t))]
  · split <;> norm_num

/-! Refresh the addresses while fixing both exposed words. -/
variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  {s : T → D} {u : O → D}
  (a : Refill s u x L) (b : Refill s u y R)

section

/-- One pair of centers and a random shift for each player. -/
def fiber (G : Game X Y A B) (i : I) (j : J) (f : (D → Bool) → ℝ) :=
  prob a.p b.p S.ψ (fun l => S.alice (a.go i l)) (fun r => S.bob (b.go j r))
    (fun l r v w => f (profile G x y (a.go i l) (b.go j r) v w))

omit [Fintype D] [DecidableEq D] in
/-- Independent address refresh preserves the joint uniform law. -/
lemma steady (F : I → J → ℝ) :
    (UI).E (fun i => (UJ).E (fun j => a.p.E fun l => b.p.E fun r => F (a.go i l) (b.go j r))) =
      (UI).E fun i => (UJ).E (F i) := by
  rw [← a.steady (fun i => (UJ).E (F i))]
  refine (UI).cong fun i => ?_
  rw [(UJ).flip]
  exact a.p.cong fun l => b.steady (F (a.go i l))

/-- Averaging refreshed strategies recovers the original sampled play. -/
lemma restore_play (f : (D → Bool) → ℝ) :
    (UI).E (fun i => (UJ).E fun j => fiber S a b G i j f) = sample S G x y f :=
  steady a b (fun i j => ∑ v, ∑ w, f (profile G x y i j v w) * S.corr i j v w)

variable [Fintype O] [Fintype T] [Nonempty A] [Nonempty B] {δ r : ℝ}

/-- Charge the uninspected failures conditional on fixed exposed words. -/
theorem fiber_charge (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (i : I) (j : J) :
    Fintype.card O * (r*(1-r)*δ) * fiber S a b G i j (hit s) -
      (1-r)*fiber S a b G i j (fun m => hit s m * count u m) ≤
    2*r*(1-fiber S a b G i j (hit s)) := by
  obtain ⟨K,_,d,e,c⟩ := cmp
  let m := fun v : D → A => fun t => d (x i (s t)) (y j (s t)) (v (s t))
  let n := fun w : D → B => fun t => e (x i (s t)) (y j (s t)) (w (s t))
  have ok (l : L) (k : R) (v : D → A) (w : D → B) :
      hit s (profile G x y (a.go i l) (b.go j k) v w) =
        if m v = n w then 1 else 0 := by
    simp only [hit,profile,c,a.fixed,b.fixed,m,n,funext_iff]
  have norm : BridgeJoin.sq S.ψ = 1 := by rw [BridgeJoin.sq,S.norm_ψ,Complex.one_re]
  have z := flags S.ψ (fun l => S.alice (a.go i l)) (fun k => S.bob (b.go j k)) m n
    (fun o v => v (u o)) (fun o w => w (u o)) g ht hq hd hr hu norm (a.fresh i) (b.fresh j)
  simp only [fiber,ok,ite_mul,one_mul,zero_mul]
  exact z

end

/-! Recover the original play and average the affine estimates. -/
variable [Fintype O] [Fintype T] [Nonempty A] [Nonempty B] {δ r : ℝ}

include a b in
/-- Average the fixed-word charge over the original play. -/
theorem conditional (g : Free G) (cmp : Comparison G)
    (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) :
    Fintype.card O * (r*(1-r)*δ) * sample S G x y (hit s) -
      (1-r)*sample S G x y (fun m => hit s m * count u m) ≤
    2*r*(1-sample S G x y (hit s)) := by
  have e := (UI).mono fun i => (UJ).mono fun j =>
    fiber_charge S a b g cmp ht hq hd hr hu i j
  simp only [Draw.sub,Draw.scale,Draw.const,restore_play] at e
  exact e

variable [Fintype H] {c : ℝ} (W : Screen H D T O c)

omit [Fintype T] [Nonempty A] [Nonempty B] in
omit [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] in
/-- Average the conditional comparison over the inspection law. -/
lemma incident :
    W.μ.E (fun i => sample S G x y (fun m => hit (W.see i) m * count (W.rest i) m)) ≤
    c*(1-W.μ.E (fun i => sample S G x y (hit (W.see i)))) := by
  rw [avg_sample,avg_sample,← charge]
  exact mono S W.bound

/-- Average the screen bound. It suffices to exhibit a locally uniform refresh of each one of the
two addresses. -/
theorem averaged (a : ∀ h, Refill (W.see h) (W.rest h) x L)
    (b : ∀ h, Refill (W.see h) (W.rest h) y R)
    (g : Free G) (cmp : Comparison G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) :
    let P := W.μ.E (fun i => sample S G x y (hit (W.see i)))
    Fintype.card O * (r*(1-r)*δ) * P ≤ ((1-r)*c + 2*r)*(1-P) := by
  have e := W.μ.mono fun i => conditional S (a i) (b i) g cmp ht hq hd hr hu
  rw [Draw.sub,Draw.scale,Draw.scale,Draw.scale,Draw.sub,Draw.const] at e
  have l := mul_le_mul_of_nonneg_left (incident (G:=G) (x:=x) (y:=y) S W)
    (sub_nonneg.mpr hu)
  dsimp only
  linarith only [l,e]

end

/-! Finite value bound for an arbitrary screen and refresh. -/

variable
  [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] [Fintype D] [DecidableEq D]
  [Fintype A] [Fintype B]
  {G : Game X Y A B} {x : I → D → X} {y : J → D → Y}
local notation "UI" => Draw.uniform I
local notation "UJ" => Draw.uniform J

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] [Fintype L] [Fintype R]
  [Fintype T] [Fintype O] [Fintype H] [Nonempty A] [Nonempty B]
  {δ r c v : ℝ} (W : Screen H D T O c)

/-- Direct linear certificate for an upper bound v, with no normalized postselected state and no
assumption on the probability of passing (eq:quadratic). -/
theorem bound (a : ∀ h, Refill (W.see h) (W.rest h) x L)
    (b : ∀ h, Refill (W.see h) (W.rest h) y R)
    (g : Free G) (cmp : Comparison G) (ht : G.total ≠ 0) (hq : G.qValue ≤ 1-δ)
    (hd : 0 ≤ δ) (hr : 0 < r) (hu : r ≤ 1) (hc : 0 ≤ c) (hv : 0 ≤ v)
    (cert : ((1-r)*c + 2*r)*(1-v) ≤ Fintype.card O * (r*(1-r)*δ) * v) :
    (game G x y).qValue ≤ v := by
  apply Game.qValue_le _ hv
  intro ι κ _ _ _ _ S
  have e := averaged S W a b g cmp ht hq hd hr hu
  let P := W.μ.E fun i => sample S G x y (hit (W.see i))
  have l : (game G x y).winProb S.corr ≤ P :=
    (W.μ.const _).symm.le.trans (W.μ.mono fun i => pass_le S G x y (W.see i))
  refine l.trans ?_
  have r' := sub_nonneg.mpr hu
  have pos : 0 < Fintype.card O * (r*(1-r)*δ) + ((1-r)*c + 2*r) := by positivity
  apply le_of_mul_le_mul_left _ pos
  dsimp only [P]
  dsimp only at e
  linarith only [cert,e]

end

/-! Number of inspected failures for pairwise uniform graphs. -/
variable {H T F : Type} [Fintype H] [Fintype T] [Fintype F] [Nonempty F]
  {p : Draw H} {z : T → H → F}
local notation "UF" => Draw.uniform F

namespace Letters

variable (h : Letters p z) (f : T → F → ℝ)

include h

/-- Compute the mean number of inspected marks from uniform marginals. -/
lemma first : p.E (fun i => ∑ t, f t (z t i)) = ∑ t, (UF).E (f t) := by
  rw [Draw.sum]
  exact sum_congr rfl fun t _ => h.one t _

omit [Fintype T] in
/-- Separate diagonal and distinct positions in a pairwise independent word. -/
lemma second (t u : T) (hf : ∀ t a, f t a ∈ Set.Icc (0:ℝ) 1) :
    p.E (fun i => f t (z t i)*f u (z u i)) ≤
    (UF).E (f t)*(UF).E (f u) + if t = u then (UF).E (f t) else 0 := by
  by_cases e : t = u
  · subst u
    rw [if_pos rfl]
    refine le_add_of_nonneg_of_le (mul_self_nonneg _) ?_
    refine (p.mono (g := fun i => f t (z t i)) ?_).trans_eq (h.one t (f t))
    exact fun i => mul_le_of_le_one_right (hf _ _).1 (hf _ _).2
  rw [if_neg e,add_zero,h.two t u e (fun a b => f t a*f u b)]
  simp only [Draw.scale,Draw.scale',le_refl]

/-- Bound the second moment of the sum of inspection indicators. -/
theorem rawMoment (hf : ∀ t a, f t a ∈ Set.Icc (0:ℝ) 1) :
    p.E (fun i => (∑ t, f t (z t i))^2) ≤
      (∑ t, (UF).E (f t))^2 + ∑ t, (UF).E (f t) := by
  have k := sum_le_sum (s := univ) fun t _ =>
    sum_le_sum (s := univ) fun u _ => h.second f t u hf
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,← Finset.mul_sum,
    ← Finset.sum_mul,← p.sum] at k
  simpa only [pow_two] using k

end Letters

/-! Separate zero inspected failures from the rest. -/
section

/-- Bound the probability of an event supported on zero counts by two moments. -/
lemma zero_charge (V P : H → ℝ) {m : ℝ} (n : 0 ≤ m)
    (a : p.E V = m) (b : p.E (fun i => (V i)^2) ≤ m^2+m)
    (z : ∀ i, P i = 0 ∨ (P i = 1 ∧ V i = 0)) :
    m*p.E P ≤ 1-p.E P := by
  have k : 0 ≤ p.E (fun i => (1-P i)*(m+1)^2 - (2*(m+1))*V i + (V i)^2) := by
    apply p.nn
    intro i
    rcases z i with h|⟨h,g⟩
    · rw [h]
      nlinarith only [sq_nonneg (m+1-V i)]
    · rw [h,g]; norm_num
  rw [p.add,p.sub,p.scale',p.sub,p.const,p.scale,a] at k
  apply le_of_mul_le_mul_left _ (show 0 < m+1 by positivity)
  linarith only [k,b]

namespace Letters
variable (h : Letters p z) (s : H → T → T × F)
  (b : T × F → Bool)

/-- Failure indicator on a vertical fiber. -/
def miss (t : T) (a : F) := if b (t,a) then (0:ℝ) else 1

/-- Expected number of inspected failures. -/
def meanMiss := ∑ t, (UF).E (miss b t)

include h in
/-- Use the second moment to charge inspected success to mean failures. -/
lemma no_fail (hs : ∀ i t, s i t = (t,z t i)) :
    meanMiss b * p.E (fun i => hit (s i) b) ≤ 1-p.E (fun i => hit (s i) b) := by
  have ok t a : miss b t a ∈ Set.Icc (0:ℝ) 1 := by
    unfold miss
    split <;> simp
  apply zero_charge (fun i => ∑ t, miss b t (z t i)) _
    (sum_nonneg fun t _ => (UF).nn fun a => (ok t a).1) (h.first (miss b)) (h.rawMoment _ ok)
  intro i
  unfold hit
  split
  · rename_i g
    right
    refine ⟨rfl,sum_eq_zero fun t _ => ?_⟩
    exact if_pos ((hs i t) ▸ g t)
  · exact Or.inl rfl

end Letters

end

/-! Uniform inspection of the graph of a pairwise-independent word. -/
namespace Letters

variable {O : Type} [Fintype O] (h : Letters p z) (b : T × F → Bool)

/-- Express the total number of misses in terms of the expected inspected count. -/
theorem total_miss :
    (∑ i : T × F, miss b i.1 i.2) = (Fintype.card F:ℝ)*meanMiss b := by
  have n : (Fintype.card F : ℝ) ≠ 0 := by positivity
  simp only [Fintype.sum_prod_type,meanMiss,Draw.E,Draw.uniform,← Finset.mul_sum,
    mul_inv_cancel_left₀ n]

/-- Every injective list of outside sites contains at most all misses. -/
lemma count_le (u : O → T × F) (e : Function.Injective u) :
    count u b ≤ (Fintype.card F:ℝ)*meanMiss b := by
  rw [← total_miss]
  let f := fun i : T × F => miss b i.1 i.2
  have g (i) : 0 ≤ f i := by unfold f miss; split <;> norm_num
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image u)) (fun i _ _ => g i))
  rw [sum_image e.injOn]
  rfl

/-- Graph directions suffice, with c exactly the alphabet size. No regularity assumption on the
failure set is used. -/
def screen (h : Letters p z) (u : H → O → T × F) (e : ∀ i, Function.Injective (u i)) :
    Screen H (T × F) T O (Fintype.card F) where
  μ := p
  see i t := (t,z t i)
  rest := u
  bound b := by
    let s := fun i t => (t,z t i)
    have k := h.no_fail s b (fun _ _ => rfl)
    have a (i) : 0 ≤ hit (s i) b := by unfold hit; split <;> norm_num
    have m := p.mono fun i => mul_le_mul_of_nonneg_left (count_le b (u i) (e i)) (a i)
    rw [p.scale'] at m
    refine m.trans ?_
    rw [mul_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left k (by positivity)

end Letters

end MIPStar.GapFormal.Power
