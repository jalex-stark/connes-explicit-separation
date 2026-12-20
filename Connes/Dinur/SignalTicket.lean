import Connes.AgyGap.AgyTicket
import Connes.Dinur.Mirrors

/-! Uniform seven-bit questions for the repetition and communication bounds.
Each original cell has a distinguished preimage. Individual charge at the
new total mass suffices for the Meridian contradiction. -/

namespace MIPStar.Connes.Dinur.Seven
open Square Win Fold65 Phase3Gap AltPort Crown Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Code := Fin 128

def dx (x : Code) : Ticket.X :=
  Ticket.spec.x.symm ⟨x.val % 121,Nat.mod_lt _ (by decide)⟩
def dy (y : Code) : Ticket.Y :=
  Ticket.spec.y.symm ⟨y.val % 101,Nat.mod_lt _ (by decide)⟩

def ix (x : Ticket.X) : Code := Fin.castLE (by decide) (Ticket.spec.x x)
def iy (y : Ticket.Y) : Code := Fin.castLE (by decide) (Ticket.spec.y y)

@[simp] theorem dx_ix (x : Ticket.X) : dx (ix x) = x := by
  apply Ticket.spec.x.injective
  unfold dx ix
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (Ticket.spec.x x).isLt)
@[simp] theorem dy_iy (y : Ticket.Y) : dy (iy y) = y := by
  apply Ticket.spec.y.injective
  unfold dy iy
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Nat.mod_eq_of_lt (Ticket.spec.y y).isLt)

def board : FiniteSpec 128 128 4 4 Code Code where
  x := Equiv.refl _
  y := Equiv.refl _
  pairs := (List.finRange 128) ×ˢ (List.finRange 128)
  test x y := Ticket.check (dx x) (dy y)

theorem pair (x y : Code) : (x,y) ∈ board.pairs :=
  List.mem_product.mpr ⟨by simp,by simp⟩

theorem mass : board.pairs.length = 16384 := by
  simp only [board,List.length_product,List.length_finRange]

theorem weight (x y : Code) : board.played.w x y = 1 := by
  rw [FiniteSpec.weight]
  have same : board.pairs.map board.encode = board.pairs := by
    have h : board.encode = id := by funext q; rfl
    rw [h, List.map_id]
  have nd : board.pairs.Nodup := (List.nodup_finRange 128).product (List.nodup_finRange 128)
  rw [same, List.count_eq_one_of_mem nd (pair x y),Nat.cast_one]

theorem win (x y : Code) (a b : I) :
    board.played.V x y a b = true ↔ Ticket.check (dx x) (dy y) a b = true :=
  (board.win x y a b).trans (and_iff_right (pair x y))

theorem q_bound : board.game.qValue ≤ 1 - (1/2 : ℝ)^270 := by
  change board.played.qValue ≤ 1 - tiny (2*123+24)
  apply board.played.qValue_le (sub_nonneg.mpr (tiny_one _))
  intro ι κ _ _ _ _ S
  by_contra! h
  obtain ⟨d,k,_,_,ψ,L,R,unit,l,r,corr⟩ := Dilate.rectangular S
  let δ := tiny 123 / (2 * (273 / 20 : ℝ))
  have pos : 0 < δ := by unfold δ; have := tiny_pos 123; positivity
  let P : Ticket.X → Obs d := fun x => ⟨L (ix x),l _⟩
  let Q : Ticket.Y → Obs k := fun y => ⟨R (iy y),r _⟩
  have paid (x : Ticket.X) (y : Ticket.Y) :
      Energy.Budget ψ (P x) (Q y) (Ticket.check x y) δ := by
    have bill := (Energy.charged board S.corr_isProb (pair (ix x) (iy y))).trans
      (mul_le_mul_of_nonneg_left (sub_le_comm.mp h.le) (by positivity))
    have cost : missProb board.played S.corr (ix x) (iy y) ≤ δ^2 := by
      simpa only [one_mul] using
        Phase3Weft.scale_charge (A:=1) (B:=1) (N:=board.pairs.length)
        (C:=273/20) (r:=123) (w:=24) (by norm_num) (by norm_num)
        (by rw [mass]; norm_num) bill
    apply le_trans _ cost
    refine le_of_eq (sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_)
    simp only [win,dx_ix,dy_iy]
    split
    · rfl
    · exact corr _ _ a b
  apply AgyGap.FastFoldMeridian.growing (η:=2*(3*δ)) (Z:=ψ) _ unit
  · unfold δ
    exact le_of_eq (by ring)
  refine ⟨fun x => P (.inl x),fun y => Q (.inl y),by positivity,?_⟩
  intro x y _
  rw [mul_div_cancel_left₀ _ (by norm_num)]
  exact Ticket.via_box pos.le paid x y

abbrev Tag := Code ⊕ Code
def oldTag : Tag → Ticket.Z := Sum.map dx dy

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def pull {X Y : Type} (S : CoStrategy Ticket.Z Ticket.Z I I H)
    (f : X → Ticket.Z) (g : Y → Ticket.Z) : CoStrategy X Y I I H where
  ψ := S.ψ
  norm_ψ := S.norm_ψ
  alice u := S.alice (f u)
  bob v := S.bob (g v)
  alice_pos _ _ := S.alice_pos _ _
  bob_pos _ _ := S.bob_pos _ _
  alice_sum _ := S.alice_sum _
  bob_sum _ := S.bob_sum _
  comm _ _ _ _ := S.comm _ _ _ _

theorem mirrored :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (S : CoStrategy Tag Tag I I H),
      (∀ z a, IsStarProjection (S.alice z a) ∧ IsStarProjection (S.bob z a) ∧
        S.alice z a S.ψ = S.bob z a S.ψ) ∧
      ∀ x y a b, board.played.V x y a b = false →
        S.corr (.inl x) (.inr y) a b = 0 := by
  obtain ⟨H,_,_,_,S,mir,perf⟩ := Ticket.mirrored
  refine ⟨H,inferInstance,inferInstance,inferInstance,pull S oldTag oldTag,
    fun z a => mir (oldTag z) a,?_⟩
  intro x y a b lose
  apply perf (dx x) (dy y) a b
  apply Bool.eq_false_iff.mpr
  intro h
  exact Bool.false_ne_true (lose.symm.trans ((win x y a b).mpr
    (((Ticket.spec.win _ _ _ _).mp h).2)))

theorem co_one : board.game.coValue = 1 := by
  obtain ⟨H,_,_,_,S,_,perf⟩ := mirrored
  let U : CoStrategy Code Code I I H := {
    ψ := S.ψ
    norm_ψ := S.norm_ψ
    alice x := S.alice (.inl x)
    bob y := S.bob (.inr y)
    alice_pos _ _ := S.alice_pos _ _
    bob_pos _ _ := S.bob_pos _ _
    alice_sum _ := S.alice_sum _
    bob_sum _ := S.bob_sum _
    comm _ _ _ _ := S.comm _ _ _ _ }
  refine board.perfect U (by rw [mass]; decide) ?_
  intro x y _ a b h
  apply perf x y a b
  exact Bool.eq_false_iff.mpr fun e => Bool.false_ne_true (h.symm.trans ((win _ _ _ _).mp e))

theorem summary :
    Phase3Weft.Result board.game 128 128 16384 270 ∧
    (∀ x y, board.played.w x y = 1) ∧
    (∀ x y, ∃ f g : I → K × Bool, ∀ a b,
      board.played.V x y a b = true ↔ f a = g b) := by
  have ht : 0 < board.played.total := by rw [board.total,mass]; norm_num
  refine ⟨⟨⟨ht,Nat.succ_pos _,Nat.succ_pos _⟩,rfl,rfl,rfl,rfl,
    board.mass.trans mass,?_,co_one,q_bound,q_bound.trans_lt (sub_lt_self _ (tiny_pos _))⟩,
      weight,?_⟩
  · intro e h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    rfl
  · intro x y
    obtain ⟨f,g,ok⟩ := Ticket.matching (dx x) (dy y)
    exact ⟨f,g,fun a b => (win x y a b).trans (ok a b)⟩

#print axioms q_bound
#print axioms co_one
#print axioms mirrored
#print axioms summary
end
end MIPStar.Connes.Dinur.Seven
