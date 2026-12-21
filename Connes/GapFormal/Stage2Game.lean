import Connes.GapFormal.CastLower

/-! sec:packed. Naming the 10-bit and 8-bit letters. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Second
open Connes.Dinur Connes.Dinur.Bridge BridgeJoin Finset
open Signal (Draw)
open Incidence (Pairing Plane Design Label)
open Sampler (Plan)
open Tableau (Role Alice Bob AKey BKey countA countB)
open StagePlay (face Answer)
open Power (Address Site Projection Letters)
open scoped Classical Kronecker
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096
local notation "U" => Draw.uniform

section

/-- Eight-bit word over the binary field. -/
abbrev Byte := Fin 8 → ZMod 2

/-- There are 256 eight-bit words. -/
lemma byte_size : Fintype.card Byte = 2^8 := by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

/-- Field size and uniform projections onto both question alphabets. -/
structure Names (K : Type) [Field K] [Fintype K] where
  size : Fintype.card K = 1024
  a : Projection K K Alice
  b : Projection K Byte Bob

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Select the eight retained coordinates from the ten-bit basis. -/
def eight : Fin 8 ↪ Fin 10 := Fin.castLEEmb (by decide)

/-- Construct both letter projections using the binary basis. -/
def names [Algebra (ZMod 2) K] (h : Fintype.card K = 1024) : Names K := by
  have e : Module.finrank (ZMod 2) K = 10 := by
    have a := Fintype.card_congr (Module.finBasis (ZMod 2) K).equivFun.toEquiv
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,h] at a
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) a.symm
  let v := Module.finBasisOfFinrankEq (ZMod 2) K e
  let a := Fintype.equivOfCardEq (h.trans Tableau.sizeA.symm)
  let b := Fintype.equivOfCardEq (show Fintype.card Byte = Fintype.card Bob from
    byte_size.trans Tableau.sizeB.symm)
  let t : K →+ Byte := {
    toFun x := fun i => v.equivFun x (eight i)
    map_zero' := by funext i; simp
    map_add' := by intros; simp [funext_iff] }
  have hs : Function.Surjective t := by
    intro x
    refine ⟨v.equivFun.symm (Function.extend eight x 0),?_⟩
    funext i
    change v.equivFun _ _ = _
    rw [LinearEquiv.apply_symm_apply]
    exact eight.injective.extend_apply _ _ i
  exact ⟨h,⟨AddMonoidHom.id _,Function.surjective_id,a,Wire.uniform_equiv a⟩,
    ⟨t,hs,b,Wire.uniform_equiv b⟩⟩

/-- Choose a field and both projections for the second quadratic step. -/
theorem available : ∃ (K : Type) (_ : Field K) (_ : Fintype K), Nonempty (Names K) := by
  letI : Fintype (GaloisField 2 10) := Fintype.ofFinite _
  refine ⟨GaloisField 2 10,inferInstance,inferInstance,⟨names ?_⟩⟩
  rw [← Nat.card_eq_fintype_card,GaloisField.card _ _ (by decide)]
  norm_num

end

/-! sec:packed. Address and position spaces and their unconditional letters. -/
section

/-- Quadratic address space for the ten-bit questions. -/
abbrev X (K : Type) := Address (Fin 2) K K
/-- Quadratic address space with an eight-bit constant term. -/
abbrev Y (K : Type) := Address (Fin 2) K Byte
/-- Evaluation positions of the second quadratic power. -/
abbrev Point (K : Type) := Site (Fin 2) K
variable {K : Type} [Field K] [Fintype K]
variable (h : Names K)

/-- Alice's question word at a quadratic address. -/
def a := Power.word (M:=Fin 2) h.a
/-- Bob's question word at a projected quadratic address. -/
def b := Power.word (M:=Fin 2) h.b

include h in
/-- Alice's address has exactly 100 bits. -/
lemma sizeX : Fintype.card (X K) = 2^100 :=
  Power.short_size (k:=10) h.size h.size

include h in
/-- Bob's address has exactly 98 bits. -/
lemma sizeY : Fintype.card (Y K) = 2^98 :=
  Power.short_size (k:=8) h.size byte_size

include h in
/-- There are two to the thirtieth evaluation positions. -/
lemma sizeP : Fintype.card (Point K) = 2^30 := Power.sites_size h.size

/-- Alice's letters are pairwise independent and uniform. -/
lemma lawA : Letters (U (X K)) (fun t x => a h x t) :=
  Power.allLetters h.a

/-- Bob's projected letters are pairwise independent and uniform. -/
lemma lawB : Letters (U (Y K)) (fun t y => b h y t) :=
  Power.allLetters h.b

end

/-! costpacked.tex. All positions, before the space exceptions (sec:packed). -/
section
variable {K : Type} [Field K] [Fintype K]
variable (h : Names K)
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
open StagePlay (Law Reads)
local notation "S₀" => (StagePlay.free G p L R f g)

/-- Supply a packed-game answer for every evaluation position. -/
abbrev Claims (Q V I K : Type) := Point K → Answer Q V I

/-- Answers are functions on the whole second address grid. -/
def full : Game (X K) (Y K) (Claims Q V I K) (Claims Q V I K) :=
  Power.powered h.a h.b (Fin 2) S₀

variable (old : Game Q Q I I)

omit [Fintype I] [Fintype C] in
/-- The second quadratic power preserves the commuting witness. -/
lemma perfect (hl : Bell.Blocks L) (hr : Bell.Blocks R)
    (test : Reads L R f g old) (m : Mirrors old.V) : Mirrors (full h G p L R f g).V :=
  Power.mirrored S₀ (StagePlay.honest G p L R f g old hl hr test m) (a h) (b h)

/-- The finite value before allowing storage exceptions is at most 0.02373. -/
theorem finite [Nonempty Q] [Nonempty I] [DecidableEq K]
    (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-20986/100000) :
    (full h G p L R f g).qValue ≤ 2373/100000 := by
  refine Power.second_packed h.a h.b (G:=S₀) h.size
    (Tableau.free _ _ _ _) (Tableau.comparison _ _ _ _) ?_
    (StagePlay.finite G p L R f g old law test ht hq (by norm_num))
  rw [StagePlay.free,Tableau.total]
  norm_num

end

/-! The six budgets and the two exact means (sec:packed). -/

/-- Per-position storage per old slot in each of the six prompt families. -/
def cost {L : Type} : Role L → ℕ
  | .one => 63047
  | .two => 5400
  | .three _ => 5400
  | .ask => 4060
  | .mirror => 3600
  | .ref _ => 20120

/-- Every question role costs at most 63047 units. -/
lemma capped {L : Type} (i : Role L) : cost i ≤ 63047 := by
  cases i <;> norm_num [cost]

/-- Storage cost of Alice's role. -/
def east (i : Alice) := cost i.1
/-- Storage cost of Bob's role. -/
def west (j : Bob) := cost j.1

/-- Compute Alice's exact mean cost including alias multiplicities. -/
lemma east_mean : (U Alice).E (fun i => (east i : ℝ)) = 14457564/1024 := by
  simp only [Draw.E,Draw.uniform,Tableau.sizeA,← mul_sum,Fintype.sum_sigma,east,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Tableau.sum_role]
  norm_num [cost,countA,Incidence.Label]

/-- Compute Bob's exact mean cost including alias multiplicities. -/
lemma west_mean : (U Bob).E (fun j => (west j : ℝ)) = 3574024/256 := by
  simp only [Draw.E,Draw.uniform,Tableau.sizeB,← mul_sum,Fintype.sum_sigma,west,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,Tableau.sum_role]
  norm_num [cost,countB]

/-! sec:packed. Cost variance using just two marginals. -/
section
variable {D H T : Type} [Fintype D] [Fintype H] [Fintype T] [Nonempty T]
    {p : Draw H} {z : D → H → T} {m : ℝ}

section

omit [Fintype D] in
/-- Distinct centered letter costs have zero cross moment and the diagonal is bounded. -/
lemma cross (l : Letters p z) {v : T → ℝ} (e : (U T).E v = 0)
    (c : ∀ t, |v t| ≤ 63047) (i j : D) :
    p.E (fun u => v (z i u) * v (z j u)) ≤ if i = j then (63047:ℝ)^2 else 0 := by
  by_cases k : i = j
  · subst j
    rw [if_pos rfl,l.one i (fun a => v a * v a)]
    refine (Draw.mono _ (g := fun _ => (63047:ℝ)^2) ?_).trans_eq (Draw.const ..)
    intro a
    rw [← pow_two,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (c _) _
  rw [if_neg k,l.two i j k (fun a b => v a * v b)]
  simp only [Draw.scale,e,mul_zero,Draw.const,le_refl]

/-- Bound total variance by the number of positions times the squared cost cap. -/
lemma variance (l : Letters p z) (w : T → ℕ) (e : (U T).E (fun a => (w a : ℝ)) = m)
    (em : m ∈ Set.Icc (0:ℝ) 63047) (c : ∀ t, w t ≤ 63047) :
    p.E (fun u => ((↑(∑ i, w (z i u)) : ℝ) - Fintype.card D * m)^2) ≤
      Fintype.card D * (63047:ℝ)^2 := by
  let v (a : T) : ℝ := w a - m
  have h : (U T).E v = 0 := by
    simp only [v,Draw.sub,e,Draw.const,sub_self]
  have b (t : T) : |v t| ≤ 63047 := by
    have cc : (w t : ℝ) ≤ 63047 := by exact_mod_cast c t
    dsimp only [v]
    rw [abs_le]
    constructor <;> linarith [em.1,em.2, Nat.cast_nonneg (α:=ℝ) (w t)]
  have k := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cross l h b i j
  simp only [sum_ite_eq,mem_univ,if_true,← mul_sum,← sum_mul,← p.sum] at k
  simpa only [v,pow_two,Nat.cast_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] using k

end

/-! Tail of a weighted pairwise independent address (sec:packed). -/

/-- Storage allowance across all positions of one second-stage address. -/
def budget : ℕ := 14300 * 2^30

/-- Indicator that a storage condition fails. -/
def excess (u : Prop) : ℝ := if u then 0 else 1

/-- Chebyshev upper bound in terms of mean cost. -/
def tail (x : ℝ) : ℝ := 63047^2 / (2^30*(14300-x)^2)

/-- Apply the variance bound to overfull addresses. -/
lemma cheb (l : Letters p z) (d : Fintype.card D = 2^30)
    (w : T → ℕ) (e : (U T).E (fun a => (w a : ℝ)) = m)
    (em : m ∈ Set.Ico (0:ℝ) 14300) (c : ∀ t, w t ≤ 63047) :
    p.E (fun u => excess ((∑ i, w (z i u)) ≤ budget)) ≤ tail m := by
  have a : 0 < 14300 - m := sub_pos.mpr em.2
  have k := variance l w e ⟨em.1,em.2.le.trans (by norm_num)⟩ c
  rw [d,Nat.cast_pow,Nat.cast_ofNat] at k
  have b : tail m * ((2:ℝ)^30*(14300-m))^2 = 2^30 * 63047^2 := by
    unfold tail
    field_simp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((2:ℝ)^30*(14300-m))^2)
  rw [b,← Draw.scale']
  refine le_trans (p.mono fun u => ?_) k
  unfold excess
  split
  · rw [zero_mul]
    exact sq_nonneg _
  next v =>
    rw [one_mul]
    apply pow_le_pow_left₀ (by positivity)
    have hk : (14300:ℝ)*2^30 ≤ ↑(∑ i, w (z i u)) := by
      exact_mod_cast (not_le.mp v).le
    linarith only [hk]

/-- Both storage tails sum to less than 0.000145. -/
lemma joint_tail : tail (14457564/1024) + tail (3574024/256) < 145/1000000 := by
  norm_num [tail]

end

/-! sec:packed. Accept all answers if either address is overfull. -/
section
variable {D E A B : Type} [Fintype D] [Fintype E] [Fintype A] [Fintype B]
    [Nonempty D] [Nonempty E] (G : Game D E A B) (l : D → Prop) (r : E → Prop)

/-- Pass immediately on an exception at either endpoint. -/
def allow : Game D E A B := { G with
  V x y u v := if l x ∧ r y then G.V x y u v else true }

/-- Accepted mass of one cell for a fixed answer distribution. -/
def accepts (P : Corr D E A B) (x : D) (y : E) :=
  ∑ i, ∑ j, if G.V x y i j then P x y i j else 0

omit [Nonempty D] [Nonempty E] [Fintype D] [Fintype E] in
/-- Acceptance with exceptions costs at most the two exceptional indicators. -/
lemma fee (P : Corr D E A B) (k : P.IsProb) (x : D) (y : E) :
    accepts (allow G l r) P x y ≤ accepts G P x y + excess (l x) + excess (r y) := by
  have h : 0 ≤ accepts G P x y :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split
      · exact k.nonneg x y i j
      · exact le_rfl
  by_cases a : l x <;> by_cases b : r y <;>
    simp only [accepts,allow,excess,a,b,and_true,and_false,if_false,if_true,k.sum_eq_one,
      add_zero,le_refl]
  all_goals unfold accepts at h; linarith only [h]

/-- Bound finite value after allowing exceptional questions on either side. -/
theorem cost_le (g : Power.Free G) {v : ℝ} (hv : 0 ≤ v)
    (h : G.qValue + (U D).E (fun x => excess (l x)) +
      (U E).E (fun y => excess (r y)) ≤ v) : (allow G l r).qValue ≤ v := by
  apply Game.qValue_le _ hv
  intro ι κ _ _ _ _ S
  refine le_trans ?_ (le_trans (add_le_add_left (add_le_add_left (G.le_qValue S) _) _) h)
  change avg G (accepts (allow G l r) S.corr) ≤ avg G (accepts G S.corr) + _ + _
  rw [g.avg,g.avg]
  refine le_trans ((U D).mono fun x => (U E).mono fun y => fee G l r S.corr S.corr_isProb x y) ?_
  simp only [Draw.add,Draw.const,le_refl]

end

/-! Uniform game after applying the storage cap (sec:packed). -/
variable {K : Type} [Field K] [Fintype K]
variable (h : Names K)
variable {F V Q I C : Type} [Field F] [Fintype F] [CharP F 2]
    [AddCommGroup V] [Module F V] [Fintype V] [DecidableEq V]
    [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (G : Design F V) (p : Pairing F V) (L R : Plan F Q V) (f g : V → I → C)
open StagePlay (Law Reads)
local notation "S₀" => (StagePlay.free G p L R f g)

/-- Require Alice's total address cost to fit the budget. -/
def fitsA (x : X K) := (∑ t, east (a h x t)) ≤ budget
/-- Require Bob's total address cost to fit the budget. -/
def fitsB (y : Y K) := (∑ t, west (b h y t)) ≤ budget

/-- Apply the first storage tail estimate. -/
lemma excessA : (U (X K)).E (fun x => excess (fitsA h x)) ≤ tail (14457564/1024) :=
  cheb (lawA h) (sizeP h) east east_mean (by constructor <;> norm_num) (fun i => capped i.1)

/-- Apply the second storage tail estimate. -/
lemma excessB : (U (Y K)).E (fun y => excess (fitsB h y)) ≤ tail (3574024/256) :=
  cheb (lawB h) (sizeP h) west west_mean (by constructor <;> norm_num) (fun j => capped j.1)

/-- The game to be represented by two records and seven rows. -/
def packed := allow (full h G p L R f g) (fitsA h) (fitsB h)

omit [Fintype Q] [Fintype I] [Fintype C] in
/-- The exception rule preserves the independent uniform question law. -/
lemma free : Power.Free (packed h G p L R f g) := Power.uniform _

omit [Fintype Q] [Fintype I] [Fintype C] in
/-- Total question mass remains one. -/
lemma total : (packed h G p L R f g).total = 1 := by
  change (full h G p L R f g).total = 1
  unfold full Power.powered Power.game
  rw [free_total]

variable (old : Game Q Q I I)

/-- The capped second power retains a finite-dimensional gap of at least 0.975. -/
theorem gap [Nonempty Q] [Nonempty I] [DecidableEq K]
    (law : Law L R old) (test : Reads L R f g old)
    (ht : old.total ≠ 0) (hq : old.qValue ≤ 1-20986/100000) :
    (packed h G p L R f g).qValue ≤ 1-975/1000 := by
  refine cost_le _ _ _ (Power.uniform _) (by norm_num) ?_
  refine (add_le_add (add_le_add (finite h G p L R f g old law test ht hq)
    (excessA h)) (excessB h)).trans ?_
  linarith only [joint_tail]

end MIPStar.GapFormal.ScalePrice.Second
