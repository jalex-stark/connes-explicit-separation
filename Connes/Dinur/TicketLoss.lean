import Connes.Dinur.Ticket
import Connes.Phase3Gap.Malt
import Connes.Phase3Weft.Exact

/-! Pass a masked bit comparison through the two added questions.
The same finite-dimensional players are allowed to correlate the entire answer. -/
namespace MIPStar.Connes.Dinur.Ticket
open Square Win Fold65 Phase3Gap AltPort Crown Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {d k : ℕ} {ψ : Rect d k} {ε : ℝ}
    {P : X → Obs d} {Q : Y → Obs k}

def rep (j : J) (b : Bool) : I := if b then (if j = 0 then 2 else 1) else 0
theorem rep_sign : ∀ j b, sign (rep j b) j = b := by decide +kernel

theorem via_box (e : 0 ≤ ε)
    (budget : ∀ x y, Energy.Budget ψ (P x) (Q y) (check x y) ε)
    (x : Fin 65) (y : Fin 45) :
    Test ψ (P (.inl x)) (Q (.inl y)) (table.check x y) (table.color y) (3*ε) := by
  intro f g mask dep good
  by_cases sf : sampled x y = true
  · obtain ⟨t,rfl',hc⟩ := recover _ _ sf
    subst x
    let z := fun a : I => f (rep (col t) (boxBit a))
    have one := Energy.projection (budget (.inl (row t)) (.inr t)) e f z (by
      intro i j a
      simp only [check,if_pos,beq_iff_eq] at a
      apply dep
      rw [←hc,rep_sign,a])
    have two := Energy.projection (budget (.inr t) (.inr t)) e z z (by
      intro i j a
      simp only [check,if_pos,beq_iff_eq] at a
      simp only [z,a])
    have three := restricted (budget (.inr t) (.inl y)) e z g mask (by
      intro i j a m
      apply good _ _ _ m
      simp only [check,hc,if_pos] at a
      exact patch_ok _ _ hc i j _ a (rep_sign _ _))
    exact (((one.trans two.symm).rproj ((Q (.inl y)).pick_proj mask)).trans three).mono
      (by linarith)
  · have same : check (.inl x) (.inl y) = table.check x y := by
      funext i j
      simp [check,sf]
    exact (restricted (same ▸ budget (.inl x) (.inl y) :
      Energy.Budget ψ (P (.inl x)) (Q (.inl y)) (table.check x y) ε) e f g mask good).mono
        (by linarith)

theorem q_bound : spec.game.qValue ≤ 1 - (1/2:ℝ)^276 := by
  change spec.played.qValue ≤ 1 - tiny (2*123+30)
  apply spec.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,ψ,L,R,unit,l,r,corr⟩ := Dilate.rectangular S
  let δ := tiny 123 / (2*126)
  have pos : 0 < δ := by unfold δ; have := tiny_pos 123; positivity
  let P : X → Obs d := fun x => ⟨L (spec.x x),l _⟩
  let Q : Y → Obs k := fun y => ⟨R (spec.y y),r _⟩
  have paid (x : X) (y : Y) : Energy.Budget ψ (P x) (Q y) (check x y) δ := by
    have bill := (Energy.charged spec S.corr_isProb (pair_mem x y)).trans
      (mul_le_mul_of_nonneg_left (sub_le_comm.mp h.le) (by positivity))
    have cost : missProb spec.played S.corr (spec.x x) (spec.y y) ≤ δ^2 := by
      simpa only [one_mul] using
        Phase3Weft.scale_charge (A:=1) (B:=1) (N:=spec.pairs.length)
        (C:=126) (r:=123) (w:=30) (by norm_num) (by norm_num)
        (by rw [mass]; norm_num) bill
    apply le_trans _ cost
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    simp only [FiniteSpec.win,pair_mem,true_and]
    rw [show spec.test x y a b = check x y a b from rfl]
    split
    · rfl
    · exact corr _ _ a b
  apply FastFold.growing (η:=2*(3*δ)) (Z:=ψ) _ unit
  · unfold δ
    exact le_of_eq (by ring)
  refine ⟨fun x => P (.inl x),fun y => Q (.inl y),by positivity,?_⟩
  intro x y _
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  exact via_box pos.le paid x y

#print axioms via_box
#print axioms q_bound
end
end MIPStar.Connes.Dinur.Ticket
