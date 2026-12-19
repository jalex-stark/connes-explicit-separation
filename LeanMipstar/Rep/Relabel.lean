/-
Copyright: lean-mipstar project.
-/
import LeanMipstar.Game.Basic

/-! Finite strategy relabelling. This excerpt from lean-mipstar's
Rep.Relabel retains the outcome push-forward, correlation formula
and accepted mass identity used in Connes.ThinRepeat.Quantum. -/

open scoped Kronecker ComplexOrder
open Matrix Finset

set_option linter.unusedSectionVars false

namespace MIPStar

namespace Rep

section POVMMap

variable {A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A']
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The push-forward of a POVM along a map of outcomes: `E'_{a'} = ∑_{a : f a = a'} E_a`. -/
noncomputable def povmMap (P : POVM A ι) (f : A → A') : POVM A' ι where
  E a' := ∑ a ∈ univ.filter (fun a => f a = a'), P.E a
  posSemidef a' := Matrix.posSemidef_sum _ (fun a _ => P.posSemidef a)
  sum_eq_one := by rw [Finset.sum_fiberwise univ f P.E]; exact P.sum_eq_one

theorem povmMap_E (P : POVM A ι) (f : A → A') (a' : A') :
    (povmMap P f).E a' = ∑ a ∈ univ.filter (fun a => f a = a'), P.E a := rfl

theorem fsum_kronecker_fsum {α β κ κ' : Type*} (s : Finset α) (t : Finset β)
    (E : α → Matrix κ κ ℂ) (F : β → Matrix κ' κ' ℂ) :
    (∑ a ∈ s, E a) ⊗ₖ (∑ b ∈ t, F b) = ∑ a ∈ s, ∑ b ∈ t, E a ⊗ₖ F b := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul_sum]

end POVMMap

section Relabel

variable {X₁ Y₁ A₁ B₁ X₂ Y₂ A₂ B₂ : Type*}
variable [Fintype X₁] [Fintype Y₁] [Fintype A₁] [Fintype B₁]
variable [Fintype X₂] [Fintype Y₂] [Fintype A₂] [Fintype B₂] [DecidableEq A₂] [DecidableEq B₂]
variable {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

/-- The relabelled strategy: on questions `(x, y)` of `G₂`, measure `S` on `(hX x, hY y)` and
report `(fA a, fB b)`. Same state, same local spaces. -/
noncomputable def relabelStrat (S : QStrategy X₁ Y₁ A₁ B₁ ιA ιB) (hX : X₂ → X₁) (hY : Y₂ → Y₁)
    (fA : A₁ → A₂) (fB : B₁ → B₂) : QStrategy X₂ Y₂ A₂ B₂ ιA ιB where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice x := povmMap (S.alice (hX x)) fA
  bob y := povmMap (S.bob (hY y)) fB

theorem corr_relabelStrat (S : QStrategy X₁ Y₁ A₁ B₁ ιA ιB) (hX : X₂ → X₁) (hY : Y₂ → Y₁)
    (fA : A₁ → A₂) (fB : B₁ → B₂) (x : X₂) (y : Y₂) (a' : A₂) (b' : B₂) :
    (relabelStrat S hX hY fA fB).corr x y a' b' =
      ∑ a ∈ univ.filter (fun a => fA a = a'), ∑ b ∈ univ.filter (fun b => fB b = b'),
        S.corr (hX x) (hY y) a b := by
  simp only [QStrategy.corr, relabelStrat, povmMap_E, fsum_kronecker_fsum, Matrix.sum_mulVec,
    dotProduct_sum, Complex.re_sum]

/-- The accepted mass of the relabelled strategy at one question pair. -/
theorem accept_relabelStrat (S : QStrategy X₁ Y₁ A₁ B₁ ιA ιB) (hX : X₂ → X₁) (hY : Y₂ → Y₁)
    (fA : A₁ → A₂) (fB : B₁ → B₂) (V : A₂ → B₂ → Bool) (x : X₂) (y : Y₂) :
    (∑ a', ∑ b', if V a' b' then (relabelStrat S hX hY fA fB).corr x y a' b' else 0) =
      ∑ a, ∑ b, if V (fA a) (fB b) then S.corr (hX x) (hY y) a b else 0 := by
  simp_rw [corr_relabelStrat]
  have h1 : ∀ a' b', (if V a' b' then ∑ a ∈ univ.filter (fun a => fA a = a'),
      ∑ b ∈ univ.filter (fun b => fB b = b'), S.corr (hX x) (hY y) a b else 0) =
      ∑ a ∈ univ.filter (fun a => fA a = a'), ∑ b ∈ univ.filter (fun b => fB b = b'),
        if V (fA a) (fB b) then S.corr (hX x) (hY y) a b else 0 := by
    intro a' b'
    split_ifs with hv
    · refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, if_pos hv]
    · symm
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, if_neg hv]
  simp_rw [h1]
  rw [Finset.sum_congr rfl fun a' _ => Finset.sum_comm]
  simp only [Finset.sum_fiberwise]

end Relabel
end Rep
end MIPStar
