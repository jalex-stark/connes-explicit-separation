import Connes.GapFormal.TicketStage
import Connes.GapFormal.Advance
import Connes.GapFormal.Charges

/-! The four answer lengths in Dinur/paper/schedules.tex, including the first inspection. -/
noncomputable section
namespace MIPStar.GapFormal.AnswerCount
open Connes Connes.Dinur BridgePath BridgeJoin BridgeFiber Affine
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {m k K n b h j r t : ℕ} [NeZero K] {v w : ℝ}

/-- One affine map per local index, including its constant term. -/
abbrev Position (b r : ℕ) := Seed (ZMod 2) (Bits b) (Bits r)

theorem position (b r : ℕ) : Fintype.card (Position b r) = 2^((b+1)*r) := by
  rw [Fintype.card_prod,card_coordinate_maps (ZMod 2) b (Bits r),bits_card,
    ← pow_mul,← pow_add,Nat.mul_comm r b,Nat.add_mul,one_mul]

/-- Both complete seed lists contribute to the length of each answer. -/
theorem table {A : Type} [Fintype A] (b r q : ℕ) (ha : Fintype.card A = 2^k) :
    Fintype.card (Position b r → Position b q → A) =
      2^(k * 2^((b+1)*(r+q))) := by
  rw [Fintype.card_fun,Fintype.card_fun,ha,position,position,← pow_mul,← pow_mul,
    ← pow_add,← Nat.mul_add,Nat.add_comm q r]

theorem closedOut {D : Type} [Fintype D] (m : ℕ) (hd : Fintype.card D = 2^k) :
    Fintype.card (ClosedOut m D) = 2^(4*m+k) := by
  rw [Fintype.card_prod,Fintype.card_prod,bits_card,hd,← pow_add,← pow_add]
  congr 1
  omega

theorem finalOut {D : Type} [Fintype D] (m : ℕ) (hd : Fintype.card D = 2^k) :
    Fintype.card (FinalOut m D) = 2^(2*m+2*k) := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,bits_card,hd,← pow_add,
    ← pow_add,← pow_add]
  congr 1
  omega

/-- The actual game before enumeration. The answer count is exact on each side. -/
structure Sheet (m k : ℕ) (v : ℝ) where
  A : Type
  B : Type
  [fa : Fintype A]
  [fb : Fintype B]
  [na : Nonempty A]
  [nb : Nonempty B]
  V : Bits m → Bits m → A → B → Bool
  mir : Mirrors V
  bound : (freeGame V).qValue ≤ v
  ca : Fintype.card A = 2^k
  cb : Fintype.card B = 2^k

attribute [local instance] Sheet.fa Sheet.fb Sheet.na Sheet.nb

/-- The first three powers can themselves serve as comparison inputs. -/
structure Input (m k : ℕ) (v : ℝ) extends Sheet m k v where
  cmp : Comparison (freeGame toSheet.V)

abbrev firstBits : ℕ := 2 * 2^((588+1)*(7+7))

/-- Keep the encodings of the Ticket predicate chosen in the first inspection. -/
def initial : Input 588 (2 * 2^((588+1)*(7+7))) (4342/1000000) := by
  let p := Start.ticket_stage.choose
  have e := Start.ticket_stage.choose_spec
  let q := e.choose
  have f := e.choose_spec
  let T := f.choose
  have ex := f.choose_spec.2.1
  have cmp := f.choose_spec.1
  have he : cell T = Ticket.spec.game.toGame.V := by
    funext x y a b
    apply Bool.eq_iff_iff.mpr
    rw [cell,decide_eq_true_eq]
    exact (and_iff_left (ex x y a b)).trans (cmp x y a b).symm
  have hm : Mirrors (cell T) := by rw [he]; exact ticket_mirrors
  have hc :=
    table (A:=Fin 4) (k:=2) 588 7 7 (Fintype.card_fin 4)
  exact ⟨⟨Start.Answers (Fin 4),Start.Answers (Fin 4),
    T.win p.code.decode q.code.decode,
    inspection_mirrors T hm _ _,f.choose_spec.2.2.le,hc,hc⟩,inspection_comparison T ex _ _⟩

end MIPStar.GapFormal.AnswerCount
end

/-! The closed and terminal reductions with exact answer counts. -/
noncomputable section
namespace MIPStar.GapFormal.AnswerCount
open Connes Connes.Dinur BridgePath BridgeJoin BridgeFiber Affine
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
variable {m k K n b h j r t : ℕ} [NeZero K] {v w : ℝ}

def expanded (b r d : ℕ) := d * 2^((b+1)*(r+2))

/-- The same closed trial as Stage.closed, retaining its answers and comparison maps. -/
def Input.step (input : Input m k v) (hu : v < 1) (hw : 0 ≤ w)
    (W : Family (m+m) K n) (hn : 0 < n) (L : Layout Unit K b h j r t 2)
    (cap : let z := (Rates.bits b b h j r 2 t 2).closedPrice (bias K n)
           z^2 / (1-v+z^2) ≤ w) :
    Input b (expanded b r (4*m+k)) w := by
  obtain ⟨⟨U,V,old,hm,hq,ha,hb⟩,cmp⟩ := input
  let C := cmp.choose
  letI : Fintype C := cmp.choose_spec.choose
  have e := cmp.choose_spec.choose_spec
  let f := e.choose
  let g := e.choose_spec.choose
  have hit := e.choose_spec.choose_spec
  have existsD := reader_exists (U:=U) (V:=V)
  let D := existsD.choose
  letI : Fintype D := existsD.choose_spec.choose
  letI : Nonempty D := existsD.choose_spec.choose_spec.choose
  have d := existsD.choose_spec.choose_spec.choose_spec
  let P := Classical.choice d.2
  have hd : Fintype.card D = 2^k := d.1.trans (by rw [ha,hb,max_self])
  have mir := Square.closed_mirrors W P f g old hit hm
  let T := closedTrial P f g W
  let dl := L.rows.code.decode
  let dr := L.cols.code.decode
  refine ⟨⟨Position b r → Position b 2 → ClosedOut m D,
    Position b 2 → Position b r → ClosedOut m D,
    T.win dl dr,inspection_mirrors T mir dl dr,?_,
    table b r 2 (closedOut m hd),?_⟩,inspection_comparison T (fun _ _ _ _ => rfl) dl dr⟩
  · apply side_qValue L.rows L.cols T hw
    intro s hs
    exact (closed_prices (b:=b) (h:=h) (j:=j) (r:=r) (t:=t)
      P f g W old hn hit hq hu s hs).trans cap
  · unfold expanded
    rw [Nat.add_comm r 2]
    exact table b 2 r (closedOut m hd)

/-- The last two old answers are both present, even in cells testing only one of them. -/
def Input.last (input : Input m k v) (hv : 0 ≤ v) (hu : v ≤ 0.000317)
    (W : Family m K n) (hn : 0 < n) (L : Layout Empty K b h j r t 1)
    (cap : (Rates.bits b b h j r 2 t 1).endPrice (bias K n) v ≤ 0.964607) :
    Sheet b (expanded b r (2*m+2*k)) 0.495 := by
  obtain ⟨⟨U,V,old,hm,hq,ha,hb⟩,_⟩ := input
  let T := terminalTrial old W
  let dl := L.rows.code.decode
  let dr := L.cols.code.decode
  refine ⟨Position b r → Position b 2 → FinalOut m U,
    Position b 2 → Position b r → FinalOut m V,
    T.win dl dr,
    inspection_mirrors T (Square.last_mirrors W old hm) dl dr,
    side_qValue L.rows L.cols T (by norm_num) (terminal_prices old W hn hq hv hu cap),
    table b r 2 (finalOut m ha),?_⟩
  unfold expanded
  rw [Nat.add_comm r 2]
  exact table b 2 r (finalOut m hb)

/-- Give each answer table a different finite label. -/
def Sheet.game (S : Sheet m k v) : CGame :=
  letI := S.fa
  letI := S.fb
  describe (freeGame S.V) (fun _ _ => 1) (Fintype.equivFin _) (Fintype.equivFin _)
    (Fintype.equivFin _) (Fintype.equivFin _)

theorem Sheet.spec (S : Sheet m k v) :
    let C := S.game
    C.nX = 2^m ∧ C.nY = 2^m ∧ (∀ x y, C.toGame.w x y = 1) ∧
      C.coValue = 1 ∧ C.qValue ≤ v ∧ C.nA = 2^k ∧ C.nB = 2^k := by
  letI := S.fa
  letI := S.fb
  let c := (Fintype.card (Bits m) : ℝ)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let e := describe_labels (freeGame S.V) (fun _ _ => 1) (Fintype.equivFin _)
    (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _) (mul_pos hc hc).ne'
    (by intros; rw [Nat.cast_one,mul_one]; rfl)
  refine ⟨bits_card _,bits_card _,?_,e.co_eq.symm.trans ?_,e.q_eq.symm.le.trans S.bound,
    S.ca,S.cb⟩
  · intro i j
    unfold game describe
    rw [CGame.toGame_w,Amplify.table_weight,Nat.cast_one]
  · exact Mirrors.co_one _ S.mir ((free_total S.V).trans_ne one_ne_zero)

end MIPStar.GapFormal.AnswerCount
end

/-! The named direct binary game from schedules.tex, with a sharp answer count. -/
noncomputable section
namespace MIPStar.GapFormal
open Connes.Dinur Connes.Dinur.BridgePath Affine AnswerCount
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option exponentiation.threshold 10400

namespace AnswerCount

def secondBits : ℕ := expanded 66 14 (4*588+firstBits)
def thirdBits : ℕ := expanded 59 10 (4*66+secondBits)

def second : Input 66 secondBits 0.000392 :=
  initial.step (b:=66) (r:=14) (w:=0.000392) (K:=3000) (n:=600)
    (by norm_num) (by norm_num) (Classical.choice schedule_families.1)
    (by decide) (Classical.choice layouts.1) cap66

def third : Input 59 thirdBits 0.000317 :=
  second.step (b:=59) (r:=10) (w:=0.000317) (K:=160) (n:=40)
    (by norm_num) (by norm_num) (Classical.choice schedule_families.2.1)
    (by decide) (Classical.choice layouts.2.1) cap59

end AnswerCount

/-- Exact bits in either answer, without the extra rounding in the paper's upper bound. -/
def questions31AnswerBits : ℕ := expanded 31 9 (2*59+2*thirdBits)

theorem questions31AnswerBits_range :
    2^10392 < questions31AnswerBits ∧ questions31AnswerBits < 2^10393 := by
  decide +kernel

/-- The terminal inspection with both answer lists and the four data predicates. -/
def questions31Sheet : Sheet 31 questions31AnswerBits 0.495 :=
  third.last (b:=31) (r:=9) (K:=96) (n:=32)
    (by norm_num) le_rfl (Classical.choice schedule_families.2.2.1)
    (by decide) (Classical.choice layouts.2.2) cap31

/-- The uniform independent two-question game of the direct binary schedule. -/
def questions31Game : CGame := questions31Sheet.game

theorem questions31Game_spec :
    let C := questions31Game
    C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧ C.coValue = 1 ∧
      C.qValue ≤ 495/1000 ∧ C.nA = 2^questions31AnswerBits ∧ C.nB = 2^questions31AnswerBits := by
  rw [show (495/1000 : ℝ) = 0.495 by norm_num]
  exact questions31Sheet.spec

/-- Fewer than 2^10393 bits on each side, for the same witness as questions31. -/
theorem questions31_answers :
    ∃ C : CGame, C.nX = 2^31 ∧ C.nY = 2^31 ∧ (∀ x y, C.toGame.w x y = 1) ∧
      C.coValue = 1 ∧ C.qValue ≤ 495/1000 ∧
      C.nA ≤ 2^(2^10393-1) ∧ C.nB ≤ 2^(2^10393-1) := by
  obtain ⟨x,y,h,p,q,a,b⟩ := questions31Game_spec
  have t : questions31AnswerBits ≤ 2^10393-1 :=
    Nat.le_sub_one_of_lt questions31AnswerBits_range.2
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) t
  exact ⟨questions31Game,x,y,h,p,q,a.le.trans u,b.le.trans u⟩

end MIPStar.GapFormal
