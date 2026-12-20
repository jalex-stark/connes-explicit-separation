import Connes.GapFormal.PrismTotals
import Connes.GapFormal.PrismHistogram

/-! Dinur/paper/costreuse.tex. Package the local lists with natural
ticket weights and a bound on the number of distinct tags. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Prism
open Wire Signal Finset
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
open scoped Classical

/-- A family with a specified number of weighted lists and the exact two-slot counts
of sec:reuse. -/
def Listings (S : Finset Survivor) (d n : ℕ) : Prop :=
  ∃ (w : Fin n → ℕ) (L : Fin n → Row),
    ∀ x y, (∑ i, (w i : ℝ)*off (L i) x y) = target S d x y

/-- A small weighted list family realizes the prescribed matrix on a surviving block (sec:reuse). -/
def Makes (S : Finset Survivor) (d : ℕ) : Prop :=
  ∃ n : ℕ, n ≤ 1+10*d ∧ Listings S d n

/-- Keep the exact size while enumerating a family of multiplicity vectors (sec:reuse). -/
theorem make_exact {n : ℕ} {S : Finset Survivor} {d : ℕ} {I : Type} [Fintype I]
    (w : I → ℕ) (v : I → Values) (k : Fintype.card I = n)
    (h : ∀ i, ∑ x, v i x = 12)
    (e : ∀ x y, (∑ i, (w i:ℝ)*charge (v i) x y) = target S d x y) :
    Listings S d n := by
  subst n
  choose L hL using fun i => realize (v i) (h i)
  let t := (Fintype.equivFin I).symm
  refine ⟨w ∘ t,L ∘ t,fun x y => ?_⟩
  simp only [Function.comp_apply,hL]
  exact (t.sum_comp (fun i => (w i:ℝ)*charge (v i) x y)).trans (e x y)

/-- Build such a family from histograms and nonnegative integer weights (sec:reuse). -/
theorem make {S : Finset Survivor} {d : ℕ} {I : Type} [Fintype I]
    (w : I → ℕ) (v : I → Values) (k : Fintype.card I ≤ 1+10*d)
    (h : ∀ i, ∑ x, v i x = 12)
    (e : ∀ x y, (∑ i, (w i:ℝ)*charge (v i) x y) = target S d x y) :
    Makes S d := ⟨_,k,make_exact w v rfl h e⟩

/-- One copy of each surviving residue in a given set (sec:reuse). -/
def basic (S : Finset Survivor) : Values := fun x => if x ∈ S then 1 else 0
/-- The basic histogram has mass equal to the set size (sec:reuse). -/
lemma basic_sum (S : Finset Survivor) : ∑ x, basic S x = #S := by
  unfold basic; rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,mul_one]

/-- An intact block contributes its own list with weight 208 (sec:reuse). -/
theorem intact_exact {S : Finset Survivor} (h : #S = 12) : Listings S 0 1 := by
  apply make_exact (fun _ : Unit => 208) (fun _ => basic S) (by simp)
    (fun _ => (basic_sum _).trans h)
  intro x y
  rw [Fintype.sum_unique]
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases e : x = y <;>
    norm_num [charge,target,basic,hx,hy,e]

/-- Use one list of weight 208 on an intact block (sec:reuse). -/
theorem intact {S : Finset Survivor} (h : #S = 12) : Makes S 0 :=
  ⟨1,by decide,intact_exact h⟩

/-- Add one extra copy of the chosen surviving entry (sec:reuse). -/
def extra (S : Finset Survivor) (i : S) (x : Survivor) : ℕ :=
  basic S x + if i.val = x then 1 else 0

/-- Duplicating one of eleven entries restores twelve slots (sec:reuse). -/
lemma extra_sum {S : Finset Survivor} (h : #S = 11) (i : S) :
    ∑ x, extra S i x = 12 := by
  simp only [extra,sum_add_distrib,basic_sum,h,sum_ite_eq,mem_univ,if_true]

#print axioms make
#print axioms intact
#print axioms extra_sum
end MIPStar.GapFormal.ScalePrice.Prism
