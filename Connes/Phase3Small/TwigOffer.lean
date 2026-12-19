import Connes.Phase3Small.TwigGame
import Connes.Phase3Small.TwigDirect

/-! Supply the clipped game and the six side conditions with one and
the same dilated measurement. -/
namespace MIPStar.Connes.Phase3Small.Twig
open Square Matrix Finset Weft Phase3Weft AltPort
open Harbor (Rates)
open Braid.Frame (table)
noncomputable section
variable {l t h k : ℕ} {T : Rect h k} {δ : ℝ}
theorem coord {P : Obs h} {Q : Obs k} {V : I → I → Bool} {a b : I}
    (p : Energy.Budget T P Q V δ) (pos : 0 ≤ δ) (bad : V a b = false) :
    size (P.P a*T*Q.P b) ≤ δ := by
  apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) pos).mp
  let f := fun i j => if V i j then (0:ℝ) else size (P.P i*T*Q.P j)^2
  have v (i j : I) : 0 ≤ f i j := by unfold f; split <;> first | exact le_rfl | exact sq_nonneg _
  have g : f a b ≤ ∑ j, f a j := single_le_sum (fun j _ => v a j) (mem_univ _)
  have z : (∑ j, f a j) ≤ ∑ i, ∑ j, f i j :=
    single_le_sum (fun i _ => sum_nonneg (fun j _ => v i j)) (mem_univ _)
  simpa only [f,bad,Bool.false_eq_true,if_false] using g.trans (z.trans p)

variable {w : Mask} {τ : Bool} {r : w.p.Centers} {s : Relay l (31+t)} {u : Layout 51 l t}
  {d : Canopy.Design l 31 t} {Z : Fin t → Fern.Seed 31 t} {L : ℕ}
  (D : Rates (w:=w) τ r (s.board (u.board table)) T δ)
  (drives : Canopy.Drives (reduced D) L)
  (ready : Canopy.Ready (w:=w) τ r s u page d Z L)
  (valid : u.Valid page) (fine : Fine (w:=w) τ r s u d L)
include drives ready valid fine
set_option maxHeartbeats 2000000 in
theorem start (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧
      ∃ p : Attempt page Y (2*(L:ℝ)*δ), Safe p := by
  obtain ⟨d',k',_,_,Y,P,Q,e,hp,hq,hr⟩ := Dilate.rectangular (Canopy.game (reduced D) d valid ht)
  let P' : Fin 51 → Obs d' := fun x => ⟨P x,hp x⟩
  let Q' : Fin 31 → Obs k' := fun y => ⟨Q y,hq y⟩
  have pos := D.nonneg
  have bnd (x y) (hxy : y ∈ page.choices x) :
      Energy.Budget Y (P' x) (Q' y) (page.check x y) ((L:ℝ)*δ) := by
    have g : Canopy.Edge (w:=w) τ r s u page d Z L (u.restore x) y :=
      of_decide_eq_true (List.all_eq_true.mp (ready.2.2.2.2.2 x) y hxy)
    have z := Canopy.price_axis (reduced D) drives ready valid (u.restore x)
      (by rw [valid.covers]) y (by rw [valid.covers]; exact hxy) g
    rw [valid.covers] at z
    apply le_trans _ z
    refine le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_)
    split
    · rfl
    · exact (hr x y i v).trans (Canopy.corr (reduced D) d valid ht x y i v)
  let p : Attempt page Y (2*(L:ℝ)*δ) :=
    ⟨P',Q',by positivity,by
      intro x y hxy a b mask _ good
      rw [show 2*(L:ℝ)*δ/2 = (L:ℝ)*δ by ring]
      exact Square.restricted (bnd _ _ hxy) (by positivity) a b mask good⟩
  refine ⟨d',k',Y,e,p,?_⟩
  intro x y hxy a b z good
  change size ((P' x).P a*Y*(Q' y).P b) ≤ _
  apply le_trans _ (show (L:ℝ)*δ ≤ 2*(L:ℝ)*δ by
    linarith only [show 0 ≤ (L:ℝ)*δ by positivity])
  cases g : spare x y with
  | false =>
    obtain ⟨h,k⟩ := passage x y hxy g
    exact coord (bnd x y h) (by positivity) ((k a b).trans z)
  | true =>
    apply (sq_le_sq₀ (rectHSNorm_nonneg _ _) (by positivity)).mp
    have eq := (hr x y a b).trans (Canopy.corr (reduced D) d valid ht x y a b)
    exact eq.le.trans (direct D (fine _ _ g) z (good.resolve_left (by simp [g])))

theorem offer (ht : size T = 1) :
    ∃ (d' k' : ℕ) (Y : Rect d' k'), size Y = 1 ∧
      Nonempty (Attempt table Y (43288*(6416*(2*(L:ℝ)*δ)))) := by
  obtain ⟨d',k',Y,e,p,safe⟩ := start D drives ready valid fine ht
  exact rebuild p safe e

#print axioms coord
#print axioms start
#print axioms offer
end
end MIPStar.Connes.Phase3Small.Twig
