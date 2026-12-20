import Connes.Dinur.BridgeJoin.Reweight

noncomputable section
namespace MIPStar.Connes.Dinur.BridgeJoin
open scoped MatrixOrder Kronecker ComplexOrder
open Matrix Finset
open MIPStar.Connes.Dinur.Bridge
set_option maxHeartbeats 1000000

/-! Inspection and fresh-answer masses expressed directly in the original
correlation, with one full answer outcome per player. -/

variable {F K L R X Y A B I J O P ι κ : Type}
  [Fintype F] [Fintype K] [DecidableEq K] [Fintype L] [Fintype R]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype O] [Fintype P]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (μ : Law F) (H : Scheme F L X I) (G : Scheme F R Y J)
  (r : Readout F K L R X A I O) (s : Readout F K R L Y B J P)
  (D : Local I O ι) (E : Local J P κ) (v : ι × κ → ℂ)

def matched (h : I → J → O → P → ℝ) :=
  ∑ f, μ.w f * ∑ i, H.base f i * ∑ j, G.base f j *
    ∑ o, ∑ p, if r.tag f i o = s.tag f j p then h i j o p else 0

variable (α : F → X → I → L → ℝ) (β : F → Y → J → R → ℝ)

def fresh (h : I → J → O → P → ℝ) (x : X) (y : Y) (a : A) (b : B) :=
  ∑ f, μ.w f * ∑ i, H.base f i * ∑ j, G.base f j *
    ∑ l, α f x i l * ∑ u, β f y j u *
      ∑ o, ∑ p, if r.tag f i o = s.tag f j p ∧ r.get f l u x i o = a ∧
        s.get f u l y j p = b then h i j o p else 0

def corr (i : I) (j : J) (o : O) (p : P) := pair v (D.E i o) (E.E j p)

theorem pass_match :
    pass μ (grouped H r D) (grouped G s E) v = matched μ H G r s (corr D E v) := by
  unfold pass matched
  refine sum_congr rfl fun f _ => congrArg (μ.w f * ·) ?_
  simp only [Side.mean, pair_mix_l]
  simp only [pair_mix_r, grouped]
  rw [interchange]
  simp only [group_match, corr]

theorem answer_fresh (ha : Tilt H α) (hb : Tilt G β) (x : X) (y : Y) (a : A) (b : B) :
    answer μ (grouped H r D) (grouped G s E) v x y a b =
    fresh μ H G r s α β (corr D E v) x y a b := by
  rw [answer_index, fresh]
  simp only [grouped]
  refine sum_congr rfl fun f _ => congrArg (μ.w f * ·) ?_
  rw [interchange]
  have h (l : L) (u : R) :
      (∑ k, ∑ i, H.hit f x l i * ∑ j, G.hit f y u j *
        pair v (group (D.E i) (fun o => (r.tag f i o, r.get f l u x i o)) (k,a))
          (group (E.E j) (fun p => (s.tag f j p, s.get f u l y j p)) (k,b))) =
      ∑ i, H.hit f x l i * ∑ j, G.hit f y u j *
        ∑ o, ∑ p, if r.tag f i o = s.tag f j p ∧ r.get f l u x i o = a ∧
          s.get f u l y j p = b then corr D E v i j o p else 0 := by
    rw [interchange]
    simp only [group_answers,corr]
  simp_rw [h]
  exact reweight (ha f x) (hb f y) _

/-- From the original local list measurements to a single finite strategy
on every pair of letters, including the exact law of the selected answer.
All comparisons are aggregated by equality of arbitrary local tags. -/
theorem extract [DecidableEq F] [DecidableEq L] [DecidableEq R]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (hv : sq v = 1) (ha : Tilt H α) (hb : Tilt G β) :
    ∃ (U V : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Fintype V) (_ : DecidableEq V),
      Nonempty (Transfer U V (matched μ H G r s (corr D E v)) H.coeff G.coeff
        (fresh μ H G r s α β (corr D E v))) := by
  have law := funext fun x => funext fun y => funext fun a => funext fun b =>
    answer_fresh μ H G r s D E v α β ha hb x y a b
  rw [← pass_match, ← law]
  exact transfer (grouped H r D) (grouped G s E) μ v hv

#print axioms pass_match
#print axioms answer_fresh
#print axioms extract
end MIPStar.Connes.Dinur.BridgeJoin
