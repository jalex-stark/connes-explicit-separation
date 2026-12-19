import Connes.Phase3Gap.FiveFrame

/-! On the ten active questions the outer square leaves exactly a mask.
Its three representatives are connected to every active question. -/
namespace MIPStar.Connes.Phase3Gap.Five
open Square Crown Amplify
open Tradeoff.Single (Reply Plan SlotA SlotB)
open Mux (Meter)
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

variable {n m d k r b : ℕ} {T : Rect d k} {δ : ℝ} {v : V}
  {P : Site → Meter Reply d} {R : Site → Meter Reply k}
  {p : Plan 10 10 n m} {c : Weft.Play n m}

theorem restrict (s : Errors (outer.pass full) (wrap v) P R T δ) :
    Errors reach v (fun i => P (slot i)) (fun j => R (slot j)) T δ := by
  refine ⟨s.pos,?_⟩
  intro U W _ _ _ _ i j h f g a b bad
  apply s.hit (slot i) (slot j) ⟨trivial,h⟩ f g a b
  intro u z hu hz
  simpa only [wrap,active_slot,Bool.true_and,if_true,number_slot] using bad u z hu hz

def budget (r b : ℕ) := r + (b + 38)
def bits (r b : ℕ) := budget r b * 2 + 5

theorem extract (lay : p.Valid c) (hx : p.repA = rep) (hy : p.repB = rep)
    (ok : ∀ i j, j ∈ c.choices i → covers p reach i j) (f : Weft.Forces c b)
    (ht : size T = 1) (s : Errors (outer.pass full) (wrap (p.check c)) P R T
      (281*tiny (budget r b))) : Witness (tiny r) := by
  have t : Errors reach ((grid p c lay).check (p.board c)) (fun x => P (slot x))
      (fun y => R (slot y)) T (281*tiny (budget r b)) := restrict s
  have q : 2^25 * tiny (budget r b) ≤ tiny (r+(b+13)) := tiny_mul (by unfold budget; omega)
  have h0 := (tiny_pos (budget r b)).le
  have big : 5000 * (2*(283/200*(281*tiny (budget r b)))) ≤ 1 := by
    apply le_trans _ (q.trans (tiny_one _))
    linarith only [h0]
  have h1 : 278*(283/200*(281*tiny (budget r b))) + 3*(281*tiny (budget r b)) ≤
      112000*tiny (budget r b) := by linarith only [h0]
  obtain ⟨U,A,B,hu,h⟩ := transport t t.links (connected _ hx hy) ht big h1
  apply f (payload h ok) hu
  apply le_trans _ q
  linarith only [h0]

theorem miss {C : Corr Q Q A A} (hc : C.IsProb)
    (hs : 1 - (game v).toGame.winProb C ≤ tiny (bits r b)) (x y : Q) :
    missProb (game v).toGame C x y ≤ 2^5 * tiny (budget r b * 2 + 5) := by
  have hp : 0 < (game v).toGame.total := by rw [total]; norm_num
  have h := Square.at_le (fun i j => mul_nonneg ((game v).toGame.μ_nonneg i j)
    (Square.miss_nonneg (G:=(game v).toGame) hc i j)) x y
  rw [Square.all_misses hp.ne' hc,Game.μ,uniform,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp] at h
  apply h.trans
  rw [mul_comm,total]
  exact mul_le_mul (by norm_num) hs (sub_nonneg.mpr ((game v).toGame.winProb_le_one hc))
    (by norm_num)

theorem bound (lay : p.Valid c) (hx : p.repA = rep) (hy : p.repB = rep)
    (ok : ∀ i j, j ∈ c.choices i → covers p reach i j) (f : Weft.Forces c b)
    (h : ¬ Witness (tiny r)) :
    (game (p.check c)).qValue ≤ 1 - tiny (bits r b) := by
  let v := p.check c
  change (game v).toGame.qValue ≤ _
  apply (game v).toGame.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! e
  obtain ⟨d,k,_,_,T,P,R,ht,hp,hr,hc⟩ := Mux.asymmetric (A:=Q) (B:=Q) (α:=A) (β:=A) S
  let P' : Q → Meter A d := fun x => ⟨P x,hp x⟩
  let R' : Q → Meter A k := fun y => ⟨R y,hr y⟩
  have hm := miss (v:=v) (r:=r) (b:=b) S.corr_isProb (sub_le_comm.mp e.le)
  obtain ⟨U,P'',R'',hu,he⟩ := first_layer outer (wrap v) (fun _ => decode)
    (fun _ => decode) (G:=(game v).toGame) (spec v) S.corr_isProb
    (r:=budget r b) (w:=5) (by unfold budget; omega) hm P' R' hc ht
  exact h (extract lay hx hy ok f hu he)

structure Result (a : CGame) (b : ℕ) : Prop where
  valid : a.IsValid
  nX : a.nX = 5
  nY : a.nY = 5
  nA : a.nA = 34
  nB : a.nB = 34
  weights : a.weights.length = 25
  co : a.coValue = 1
  q : a.qValue ≤ 1 - tiny b
  strict : a.qValue < 1

theorem close [NeZero n] [NeZero m] {G : Type} [Group G] {j : G} (hj : j ≠ 1)
    (hc : ∀ g : G, j*g = g*j) (hg : Double.Good c)
    (lay : p.Valid c) (hx : p.repA = rep) (hy : p.repB = rep)
    (ok : ∀ i j, j ∈ c.choices i → covers p reach i j) (f : Weft.Forces c b)
    (h : ¬ Witness (tiny r)) :
    Result (game (p.check c)) (bits r b) := by
  obtain ⟨E,_,_,_,S,hS⟩ := Tradeoff.Single.perfect_strat p c hj hc hg
  have hco := perfect (v:=p.check c) hj hc S hS
  have hq := bound lay hx hy ok f h
  refine ⟨?_,rfl,rfl,rfl,rfl,table_size _ _,hco,hq,
    hq.trans_lt (sub_lt_self _ (tiny_pos _))⟩
  by_contra bad
  exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans hco)

#print axioms restrict
#print axioms extract
#print axioms close
end
end MIPStar.Connes.Phase3Gap.Five
