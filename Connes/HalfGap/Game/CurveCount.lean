import Connes.HalfGap.Base
import Connes.HalfGap.Game.Caps
import Connes.HalfGap.Game.Condition
import Connes.HalfGap.Game.Local

/-! The five exact tail capacities by prefix sums. -/
noncomputable section
namespace MIPStar.GapFormal.HalfGap.Codes
open Wire Curve Finset Module
open ScalePrice.Wire (evalAt root_set)
open ScalePrice.SumTest (Degree)
open ScalePrice.Codes (Highest)
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
variable {F : Type} [Field F]

section

namespace Adjacent

/-- Bound the first exponent by m and every adjacent sum by thirteen (eq:capacity). -/
def fits {n : ℕ} (m : ℕ) (a : Fin n → Fin 14) :=
  (∀ i : Fin n, i.val = 0 → (a i).val ≤ m) ∧
    ∀ i j, i.val+1 = j.val → (a i).val+(a j).val ≤ 13

/-- Exponent words satisfying the initial and adjacency bounds (eq:capacity). -/
abbrev Words (n m : ℕ) := {a : Fin n → Fin 14 // fits m a}

/-- Number of admissible exponent words of length n (eq:capacity). -/
def size (n m : ℕ) := Fintype.card (Words n m)
variable {n m : ℕ}

/-- Peel off the first exponent and update the bound on the tail (eq:capacity). -/
lemma cut (a : Fin (n+1) → Fin 14) : fits m a ↔
    (a 0).val ≤ m ∧ fits (13-(a 0).val) (Fin.tail a) := by
  constructor
  · rintro ⟨h,k⟩
    refine ⟨h 0 rfl,?_,fun i j e => k i.succ j.succ (by simp [e])⟩
    intro i hi
    have h' := k 0 i.succ (by simp [hi])
    unfold Fin.tail
    omega
  · rintro ⟨h,r,k⟩
    refine ⟨fun i e => by rw [show i = 0 from Fin.ext e]; exact h,?_⟩
    intro i j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    refine Fin.cases ?_ (fun t => ?_) i
    · intro e
      have ht := r l (by simpa using e.symm)
      unfold Fin.tail at ht
      omega
    · intro e
      exact k t l (by simpa using e)

/-- Bijection from nonempty words to an initial exponent and its admissible tail (eq:capacity). -/
def uncons (h : m ≤ 13) : Words (n+1) m ≃ Σ i : Fin (m+1), Words n (13-i.val) where
  toFun a :=
    let t := (cut a.val).mp a.property
    ⟨⟨_,Nat.lt_succ_of_le t.1⟩,Fin.tail a.val,t.2⟩
  invFun b :=
    let x : Fin 14 := ⟨b.1.val,by omega⟩
    ⟨Fin.cons x b.2.val,(cut _).mpr (by
      simp only [Fin.cons_zero,Fin.tail_cons]
      exact ⟨Nat.le_of_lt_succ b.1.isLt,b.2.property⟩)⟩
  left_inv a := Subtype.ext (Fin.cons_self_tail a.val)
  right_inv b := by
    rcases b with ⟨i,v⟩
    refine Sigma.ext rfl ?_
    refine heq_of_eq (Subtype.ext ?_)
    funext j
    dsimp only [Fin.tail]
    rw [Fin.cons_succ]

/-- Count admissible words by summing tail counts over the first exponent (eq:capacity). -/
lemma step (n : ℕ) (h : m ≤ 13) :
    size (n+1) m = ∑ i ∈ range (m+1), size n (13-i) := by
  rw [size,Fintype.card_congr (uncons h),Fintype.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun i => size n (13-i)) _

/-- For every initial bound there is a unique empty word (eq:capacity). -/
lemma initial (m : ℕ) : size 0 m = 1 := by
  have : Nonempty (Words 0 m) :=
    ⟨⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩⟩
  exact Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary _,fun _ => Subsingleton.elim _ _⟩
end Adjacent
end

section

namespace Adjacent

/-- Read a proposed count from the finite row, using zero outside it (eq:capacity). -/
def value (v : List ℕ) (i : ℕ) := v[i]?.getD 0

/-- Certificate for every possible initial bound at the given length (eq:capacity). -/
def Row (n : ℕ) (v : List ℕ) := ∀ i : Fin 14, size n i.val = value v i.val

/-- Verify the next table row by the prefix-sum recurrence (eq:capacity). -/
lemma advance {n : ℕ} {u v : List ℕ} (h : Row n u)
    (k : ∀ i : Fin 14, value v i.val =
      (if i.val = 0 then 0 else value v (i.val-1))+value u (13-i.val)) :
    Row (n+1) v := by
  intro m
  have o (j : ℕ) (hj : j ≤ 13) : size n j = value u j := h ⟨j,by omega⟩
  suffices ∀ j : ℕ, j ≤ 13 → size (n+1) j = value v j from this m.val (by omega)
  intro j hj
  have t := k ⟨j,by omega⟩
  dsimp only at t
  induction j with
  | zero => simpa [step n hj,t] using o 13 le_rfl
  | succ j ih =>
    have hj' : j ≤ 13 := by omega
    specialize ih hj' (k ⟨j,by omega⟩)
    rw [step n hj'] at ih
    rw [step n hj,sum_range_succ,ih,t,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      o _ (by omega)]

private def v0 : List ℕ :=
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1]

private def v1 : List ℕ :=
  [1,2,3,4,5,6,7,8,9,10,11,12,13,14]

private def v2 : List ℕ :=
  [14,27,39,50,60,69,77,84,90,95,99,102,104,105]

private def v3 : List ℕ :=
  [105,209,311,410,505,595,679,756,825,885,935,974,1001,1015]

private def v4 : List ℕ :=
  [1015,2016,2990,3925,4810,5635,6391,7070,7665,8170,8580,8891,9100,9205]

private def v5 : List ℕ :=
  [9205,18305,27196,35776,43946,51611,58681,65072,70707,75517,79442,82432,84448,85463]

private def v6 : List ℕ :=
  [85463,169911,252343,331785,407302,478009,543081,601762,653373,697319,733095,760291,778596,
   787801]

private def v7 : List ℕ :=
  [787801,1566397,2326688,3059783,3757102,4410475,5012237,5555318,6033327,6440629,6772414,
   7024757,7194668,7280131]

private def v8 : List ℕ :=
  [7280131,14474799,21499556,28271970,34712599,40745926,46301244,51313481,55723956,59481058,
   62540841,64867529,66433926,67221727]

private def v9 : List ℕ :=
  [67221727,133655653,198523182,261064023,320545081,376269037,427582518,473883762,514629688,
   549342287,577614257,599113813,613588612,620868743]

private def v10 : List ℕ :=
  [620868743,1234457355,1833571168,2411185425,2960527712,3475157400,3949041162,4376623680,
   4752892717,5073437798,5334501821,5533025003,5666680656,5733902383]

private def v11 : List ℕ :=
  [5733902383,11400583039,16933608042,22268109863,27341547661,32094440378,36471064058,
   40420105220,43895262620,46855790332,49266975757,51100546925,52335004280,52955873023]

private def v12 : List ℕ :=
  [52955873023,105290877303,156391424228,205658399985,252514190317,296409452937,336829558157,
   373300622215,405395062593,432736610254,455004720117,471938328159,483338911198,489072813581]

private def v13 : List ℕ :=
  [489072813581,972411724779,1444350052938,1899354773055,2332091383309,2737486445902,
   3110787068117,3447616626274,3744026079211,3996540269528,4202198669513,4358590093741,
   4463880971044,4516836844067]

private def v14 : List ℕ :=
  [4516836844067,8980717815111,13339307908852,17541506578365,21538046847893,25282072927104,
   28729689553378,31840476621495,34577963067397,36910054450706,38809409223761,40253759276699,
   41226171001478,41715243815059]

private def v15 : List ℕ :=
  [41715243815059,82941414816537,123195174093236,162004583316997,198914637767703,
   233492600835100,265333077456595,294062767009973,319344839937077,340882886784970,
   358424393363335,371763701272187,380744419087298,385261255931365]

private def v16 : List ℕ :=
  [385261255931365,766005675018663,1137769376290850,1496193769654185,1837076656439155,
   2156421496376232,2450484263386205,2715817340842800,2949309941677900,3148224579445603,
   3310229162762600,3433424336855836,3516365751672373,3558080995487432]

/-- The first vector gives the initial prefix counts (eq:capacity). -/
private lemma row0 : Row 0 v0 := by
  intro i
  rw [initial]
  revert i
  decide +kernel

private lemma row1 : Row 1 v1 := advance row0 (by decide +kernel)

private lemma row2 : Row 2 v2 := advance row1 (by decide +kernel)

private lemma row3 : Row 3 v3 := advance row2 (by decide +kernel)

private lemma row4 : Row 4 v4 := advance row3 (by decide +kernel)

private lemma row5 : Row 5 v5 := advance row4 (by decide +kernel)

private lemma row6 : Row 6 v6 := advance row5 (by decide +kernel)

private lemma row7 : Row 7 v7 := advance row6 (by decide +kernel)

private lemma row8 : Row 8 v8 := advance row7 (by decide +kernel)

private lemma row9 : Row 9 v9 := advance row8 (by decide +kernel)

private lemma row10 : Row 10 v10 := advance row9 (by decide +kernel)

private lemma row11 : Row 11 v11 := advance row10 (by decide +kernel)

private lemma row12 : Row 12 v12 := advance row11 (by decide +kernel)

private lemma row13 : Row 13 v13 := advance row12 (by decide +kernel)

private lemma row14 : Row 14 v14 := advance row13 (by decide +kernel)

private lemma row15 : Row 15 v15 := advance row14 (by decide +kernel)

private lemma row16 : Row 16 v16 := advance row15 (by decide +kernel)

lemma counts :
    size 16 13 = 3558080995487432 ∧ size 16 12 = 3516365751672373 ∧
    size 16 11 = 3433424336855836 ∧ size 16 10 = 3310229162762600 ∧
    size 16 9 = 3148224579445603 :=
  ⟨(row16 13).trans (by decide),(row16 12).trans (by decide),
    (row16 11).trans (by decide),(row16 10).trans (by decide),(row16 9).trans (by decide)⟩

end Adjacent
end
end MIPStar.GapFormal.HalfGap.Codes
end
