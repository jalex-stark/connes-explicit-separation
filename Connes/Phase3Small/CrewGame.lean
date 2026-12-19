import Connes.Phase3Small.CrewLoss
import Connes.Phase3Small.BirchGame

/-! Completing a collection of rows in a single dilation preserves
all side conditions needed by the subsequent collections. -/
namespace MIPStar.Connes.Phase3Small.Crew
open Square Weft Matrix Finset
open Braid.Frame (table)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
variable {d k : ℕ} {T : Rect d k} {ε : ℝ} {G J' : Gates} {n : ℕ}

def Batch (G : Gates) (ε : ℝ) : Prop :=
  ∃ (d k : ℕ) (T : Rect d k), size T = 1 ∧ ∃ s : Attempt (page G) T ε, Safe s

def Stage (G J' : Gates) (n : ℕ) : Prop :=
  ∀ {d k : ℕ} {T : Rect d k} {ε : ℝ}, ∀ s : Attempt (page G) T ε,
    ∀ x, G x ≠ J' x → ∃ c, Works s x c n

theorem known (f : Frame G) {x : Fin 51} {y : Fin 31} (w : y ∈ (page G).choices x) :
    spare G x y = false := by
  have q : ∀ (p : Option J) (x : Fin 51), (∀ i, x = table.X i → p = none) →
      ∀ y ∈ (localPage p).choices x, (p.isNone || p == some (table.color y)) = true := by decide +kernel
  rw [local_choices] at w
  have h : keep G x (table.color y) = true := q _ x (fun i e => by rw [e]; exact f i) _ w
  simp [spare,h]

def row (s : Attempt (page G) T ε) (J' : Gates) (cols : Fin 51 → J) (x : Fin 51) (a : I) :=
  if G x = J' x then (s.P x).P a
  else reread (axis G x) (cols x) (s.P x) (control s (cols x)) a

theorem complete (s : Attempt (page G) T ε) (cols : Fin 51 → J)
    (r : ∀ x, G x ≠ J' x → Works s x (cols x) n) (x : Fin 51) :
    ∑ a, (row s J' cols x a)ᴴ * row s J' cols x a = 1 := by
  by_cases e : G x = J' x
  · simp only [row,e,if_true,(s.P x).ok.adj,(s.P x).ok.idem,(s.P x).ok.total]
  · simp only [row,if_neg e]
    exact total (r x e).2.1 _ _

theorem restore (s : Attempt (page G) T ε) (fr : Frame G) (safe : Safe s)
    (mn : 2 ≤ n) (cols : Fin 51 → J) (r : ∀ x, G x ≠ J' x → Works s x (cols x) n)
    (x : Fin 51) (y : Fin 31) (t : y ∈ table.choices x) (a b : I)
    (z : table.check x y a b = false) (v : visible J' x y a) :
    size (row s J' cols x a*T*(s.Q y).P b) ≤ n*ε := by
  unfold row
  split
  · rename_i w
    have g : visible G x y a := by simpa [visible,spare,keep,axis,w] using v
    have h : 1*ε ≤ n*ε := mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ n by omega)) s.pos
    exact (safe x y t a b z g).trans (by simpa only [one_mul] using h)
  · rename_i w
    exact fixed s x _ n fr safe (r x w) mn y t a b z

theorem advance (f : Frame G) (u : Frame J') (mn : 2 ≤ n) (r : Stage G J' n) :
    Batch G ε → Batch J' (8*(n*ε)) := by
  rintro ⟨d,k,T,ht,s,p⟩
  classical
  have e : ∀ x, ∃ c, G x ≠ J' x → Works s x c n := by
    intro x
    by_cases z : G x ≠ J' x
    · obtain ⟨c,t⟩ := r s x z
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

def done : Gates := fun _ => none
theorem finish (h : Batch done ε) :
    ∃ (d k : ℕ) (T : Rect d k), size T = 1 ∧ Nonempty (Attempt table T ε) := by
  obtain ⟨d,k,T,v,s,_⟩ := h
  exact ⟨_,_,T,v,⟨s⟩⟩

#print axioms restore
#print axioms advance
#print axioms finish
end
end MIPStar.Connes.Phase3Small.Crew
