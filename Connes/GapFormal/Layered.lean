import Connes.GapFormal.Recurrence
import Connes.GapFormal.Dues
import Connes.GapFormal.Tilted

/-! Dinur/paper/costexpose.tex, lem:exposed and eq:nu. Turn the fixed-set
estimates into the simultaneous trial inputs on the true distribution of counts. -/
noncomputable section
namespace MIPStar.GapFormal.Signal
open Finset Real Connes.Dinur.Transfer Connes.Dinur.CountLaw
set_option maxHeartbeats 380000

variable {n j : ℕ} {X Y A B ι κ I : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (G : Game X Y A B) (S : Play n X Y A B ι κ)
  {r : Rates} {a : Price} {w : X → Y → ℝ}

/-- Contributions over the uniform subset law (lem:exposed). -/
theorem Dues.layered {l d p : Finset (Fin n) → ℝ}
    (h : ∀ T, T.card = j → Dues r a (l T) (d T) (p T)) :
    Dues r a (layer j l) (layer j d) (layer j p) := by
  simp only [layer,div_eq_inv_mul]
  exact (Dues.sum (sets n j) fun T hT => h T (mem_sets.mp hT)).scale (by positivity)

/-- A zero-survival event has zero tilted mass (lem:exposed). -/
lemma tilted_zero (T : Finset (Fin n)) (hp : survive G S T = 0)
    (w : X → Y → ℝ) (i : Fin n) : tilted G S w T i = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun z => prob G z * given G S T z)
    (fun z _ => mul_nonneg (prod_nonneg fun _ _ => G.μ_nonneg ..)
      (given_interval G S T z).1)).mp hp
  exact sum_eq_zero fun z h => by rw [mul_left_comm,hz z h,mul_zero]

/-- Before averaging over exposed sets the loss is the sum over fresh positions. The budget is
twice the entropy of the pass mass on this set (lem:exposed). -/
def OnSet (r : Rates) (a : Price) (w : X → Y → ℝ) (T : Finset (Fin n)) : Prop :=
  Dues r a (∑ i ∈ Tᶜ, (survive G S T - survive G S (insert i T)))
    (2 * (survive G S T * (-log (survive G S T)))) (∑ i ∈ Tᶜ, tilted G S w T i)

/-- The fixed-set estimate holds with zero charges when no play survives (lem:exposed). -/
lemma free_set (T : Finset (Fin n)) (hp : survive G S T = 0) : OnSet G S r a w T := by
  have h (i : Fin n) : survive G S (insert i T) = 0 :=
    le_antisymm ((survive_mono G S (subset_insert i T)).trans hp.le) (survive_nn S G _)
  simpa only [OnSet,h,hp,tilted_zero G S T hp,sub_zero,sum_const_zero,zero_mul,mul_zero]
    using (Dues.zero (r:=r) (a:=a))

/-- The stack for one fixed subset size satisfies all scalar trial inequalities (lem:exposed). -/
theorem layer_trial (ht : G.total ≠ 0) (hj : j < n) (hw : avg G w = 1)
    (hv : avg G (fun x y => (1-w x y)^2) ≤ r.var)
    (hp : 0 < layer j (survive G S))
    (fixed : ∀ T : Finset (Fin n), T.card = j → 0 < survive G S T → OnSet G S r a w T) :
    Nonempty (Trial r a (layer j (survive G S)) (layer (j+1) (survive G S)) ((n:ℝ)-j)) := by
  have h (T : Finset (Fin n)) (hT : T.card = j) : OnSet G S r a w T := by
    rcases (survive_nn S G T).eq_or_lt with h | h
    · exact free_set G S T h.symm
    · exact fixed T hT h
  unfold OnSet at h
  have u := Dues.layered h
  rw [layer_drop hj,layer_scale] at u
  let m := (n:ℝ)-j
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hj)
  have v := u.scale (inv_pos.mpr hm).le
  rw [inv_mul_cancel_left₀ hm.ne', ← div_eq_inv_mul, ← div_eq_inv_mul] at v
  refine v.trial (tilt_covariance G S ht hj w hw hv) hm.le ?_
  rw [mul_div_cancel₀ _ hm.ne']
  refine (mul_le_mul_of_nonneg_left (layer_entropy hj.le (survive_nn S G) hp)
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq ?_
  ring

/-- No exchangeability of answers. All applications to the count certificate refer to the same S,
including the pass event and its tilt (lem:exposed). -/
theorem stack_estimates {p : I → Price} {c : I → Cut}
    (ht : G.total ≠ 0) (hw : avg G w = 1)
    (hv : avg G (fun x y => (1-w x y)^2) ≤ r.var)
    (hj : ∀ i, (c i).j < n)
    (fixed : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (S : Play n X Y A B ι κ) (i : I) (T : Finset (Fin n)), T.card = (c i).j →
        0 < survive G S T → OnSet G S r (p i) w T) :
    Estimates G n r p c := by
  intro ι κ _ _ _ _ S h i
  have pos : 0 < layer (c i).j (survive G S) := by
    rw [← pass_eq]
    rw [← zero_eq] at h
    exact (show (0:ℝ) < 0.49 by norm_num).trans_le
      (h.trans (((counts G S ht).interval (hj i).le).1))
  exact layer_trial (n:=n) (j:=(c i).j) (r:=r) (a:=p i) (w:=w)
    G S ht (hj i) hw hv pos (fixed ι κ S i)

#print axioms free_set
#print axioms layer_trial
#print axioms stack_estimates
end MIPStar.GapFormal.Signal
