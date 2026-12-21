import Deprecated.Connes.Phase3Small.CrewGame
import Deprecated.Connes.Phase3Small.BirchGameBase

/-! Completing a collection of rows in a single dilation preserves
all side conditions needed by the subsequent collections. -/
namespace MIPStar.Connes.Phase3Small.Moor
open Square Weft Matrix Finset Crew
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} {G J' : Gates} {n : ℕ}

def Stage (G J' : Gates) (n : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ}, ∀ s : Attempt (page G) T ε,
    Safe s → ∀ x, G x ≠ J' x → ∃ c, Works s x c n

theorem advance (f : Crew.Frame G) (u : Crew.Frame J') (mn : 2 ≤ n) (r : Stage G J' n) :
    Batch G ε → Batch J' (8*(n*ε)) := by
  rintro ⟨d,k,T,ht,s,p⟩
  classical
  have e : ∀ x, ∃ c, G x ≠ J' x → Works s x c n := by
    intro x
    by_cases z : G x ≠ J' x
    · obtain ⟨c,t⟩ := r s p x z
      exact ⟨c,fun _ => t⟩
    · exact ⟨0,fun m => False.elim (z m)⟩
  choose cols h using e
  obtain ⟨d',k',Y,P,Q,e',hl⟩ := Birch.layer (row s J' cols) s.Q (complete s cols h) ht
  have pos : 0 ≤ (n:ℝ)*ε := mul_nonneg (by positivity) s.pos
  have bound : ∀ x y, y ∈ (page J').choices x → ∀ a b, (page J').check x y a b = false →
      size ((P x).P a*Y*(Q y).P b) ≤ n*ε := by
    intro x y w a b z
    rw [hl]
    obtain ⟨t,u'⟩ := cut_le _ u x y w
    exact restore s f p mn cols h x y t a b ((u' a b).symm.trans z) (.inl (known u w))
  refine ⟨_,_,Y,e',Birch.certify _ P Q pos bound,?_⟩
  intro x y t a b z v
  change size ((P x).P a*Y*(Q y).P b) ≤ 8*(n*ε)
  rw [hl]
  exact (restore s f p mn cols h x y t a b z v).trans (by linarith only [pos])

end
end MIPStar.Connes.Phase3Small.Moor
