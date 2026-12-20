import Connes.GapFormal.DecodeEstimate

/-! costrank.tex, matching the largest entry in each nonempty class. -/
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


omit [Fintype B] in
/-- Extend a matching of two injective families to a permutation (sec:directions). -/
lemma partial_perm (j k : B → A) (p : Function.Injective j) (q : Function.Injective k) :
    ∃ e : Equiv.Perm A, ∀ i, e (j i) = k i := by
  let f := (Equiv.ofInjective j p).symm.trans (Equiv.ofInjective k q)
  refine ⟨f.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem f (j i) (show j i ∈ Set.range j from ⟨i,rfl⟩)]
  simp only [f,Equiv.trans_apply,Equiv.ofInjective_symm_apply]
  rfl

variable (p : Draw B) (φ : B → A)

omit [Fintype A] in
/-- Choose a maximum weight element in a nonempty fiber (sec:directions). -/
lemma fibre_best (i : Set.range φ) :
    ∃ b, φ b = i.val ∧ ∀ j, φ j = i.val → p.w j ≤ p.w b := by
  obtain ⟨j,hj⟩ := i.prop
  have hn : (univ.filter fun b => φ b = i.val).Nonempty :=
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image _ p.w hn
  exact ⟨b,(mem_filter.mp hb).2,fun k hk => hm k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

/-- Pad the vector by zeros on the left summand (sec:directions). -/
def right (u : B → ℝ) : A ⊕ B → ℝ := Sum.elim (fun _ => 0) u

/-- Simultaneously match the maximal element of every nonempty fiber (sec:directions). -/
theorem match_max : ∃ e : Equiv.Perm (A ⊕ B),
    ∀ j, p.w j ≤ right p.w (e (Sum.inl (φ j))) := by
  choose f h m using fibre_best p φ
  let l : Set.range φ → A ⊕ B := fun i => Sum.inl i.val
  let r : Set.range φ → A ⊕ B := fun i => Sum.inr (f i)
  have kl : Function.Injective l := fun _ _ e => Subtype.ext (Sum.inl.inj e)
  have kr : Function.Injective r := by
    intro i j e
    exact Subtype.ext ((h i).symm.trans ((congrArg φ (Sum.inr.inj e)).trans (h j)))
  obtain ⟨e,he⟩ := partial_perm l r kl kr
  refine ⟨e,fun j => ?_⟩
  let a : Set.range φ := ⟨φ j,j,rfl⟩
  change p.w j ≤ right p.w (e (l a))
  rw [he]
  exact m a j rfl

#print axioms match_max
end Decode
end Grove
end MIPStar.GapFormal.ScalePrice
