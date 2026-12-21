import Connes.Phase3Small.TwigLoss
import Deprecated.Connes.Phase3Small.BirchGame
import Deprecated.Connes.Phase3Small.BirchClip

namespace MIPStar.Connes.Phase3Small.Twig
open Square Win
open Braid.Frame (table)
noncomputable section
variable {d k : ℕ} {T : Rect d k} {ε : ℝ}

theorem inside (x : Fin 51) (y : Fin 31) (h : y ∈ Birch.page.choices x) :
    Birch.spare x y = false := by
  have e : ∀ x y, Birch.spare x y = true → y ∉ Birch.page.choices x := by decide +kernel
  exact Bool.eq_false_iff.mpr fun t => e _ _ t h

theorem rebuild (s : Attempt page T ε) (p : Safe s) (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧
      Nonempty (Attempt table Y (43288*(6416*ε))) := by
  obtain ⟨d',k',Y,P,Q,e,h⟩ := Birch.layer (answer s) s.Q (complete s) ht
  have g : ∀ x y, y ∈ Birch.page.choices x → ∀ a b, Birch.page.check x y a b = false →
      size ((P x).P a*Y*(Q y).P b) ≤ 802*ε := by
    intro x y w a b z
    obtain ⟨t,r⟩ := Birch.cut_le x y w
    rw [h]
    exact cost s x y a b p t ((r a b).symm.trans z) (.inl (inside _ _ w))
  have v : 0 ≤ 802*ε := by linarith only [s.pos]
  let s' := Birch.certify _ _ _ v g
  have q : Birch.Safe s' := by
    intro x y w a b z f
    change size ((P x).P a*Y*(Q y).P b) ≤ 8*(802*ε)
    rw [h]
    exact (cost s _ _ _ _ p w z f).trans (by linarith)
  rw [show 6416*ε = 8*(802*ε) by ring]
  exact Birch.rebuild s' q e

#print axioms rebuild
end
end MIPStar.Connes.Phase3Small.Twig
