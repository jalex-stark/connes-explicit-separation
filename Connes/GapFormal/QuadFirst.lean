import Connes.GapFormal.Inspection
import Connes.Dinur.TicketGame
import Connes.GapFormal.LawMixture
import Connes.GapFormal.QuadSecond

/-! costpower.tex sec:qpower. Pad the original Ticket questions to seven bits. -/
noncomputable section
namespace MIPStar.GapFormal.Power

section
open Signal Connes.Dinur Finset
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

set_option exponentiation.threshold 4096
namespace Seed
/-- Four comparison labels of the verified seven-bit input game. -/
abbrev Label := Fin 2 × Bool

/-- Recycle an original question at each unused seven-bit address. The
embedding keeps one distinguished copy of every original question. -/
def pad {X Y : Type} [Nonempty X] [Nonempty Y] (i : X ↪ Fin 128) (j : Y ↪ Fin 128)
    (H : Game X Y (Fin 4) (Fin 4)) : Game (Fin 128) (Fin 128) (Fin 4) (Fin 4) where
  w _ _ := 1
  w_nonneg _ _ := zero_le_one
  V x y := H.V (Function.invFun i x) (Function.invFun j y)

private lemma part_sum {X : Type} [Fintype X] (i : X ↪ Fin 128) (f : Fin 128 → ℝ)
    (h : ∀ u, 0 ≤ f u) : ∑ x, f (i x) ≤ ∑ u, f u := by
  rw [← Finset.sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => h u)

private lemma losses {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (H : Game X Y (Fin 4) (Fin 4)) (w : ∀ x y, H.w x y = 1) (p : Corr X Y (Fin 4) (Fin 4)) :
    ∑ x, ∑ y, (1 - Law.score H p x y) =
      (Fintype.card X : ℝ) * Fintype.card Y * (1 - H.winProb p) := by
  have e : H.total = (Fintype.card X : ℝ) * Fintype.card Y := by simp [Game.total,w]
  have ne : H.total ≠ 0 := by rw [e]; positivity
  rw [← e,mul_sub,mul_one]
  simp only [Game.winProb,Game.μ,mul_sum,← mul_assoc,mul_div_cancel₀ _ ne,w,one_mul,
    sum_sub_distrib,Law.score]
  simp [e]

/-- Restrict a seven-bit strategy to the distinguished copies. The old
12,221 pairs account for more than half the mass, so one bit of gap suffices. -/
theorem pad_gap (i : Fin 121 ↪ Fin 128) (j : Fin 101 ↪ Fin 128)
    (H : Game (Fin 121) (Fin 101) (Fin 4) (Fin 4)) (w : ∀ x y, H.w x y = 1)
    (h : H.qValue ≤ 1 - (1/2:ℝ)^276) :
    (pad i j H).qValue ≤ 1 - (1/2:ℝ)^277 := by
  refine Game.qValue_le _ (by norm_num) ?_
  intro ι κ _ _ _ _ S
  let T : QStrategy (Fin 121) (Fin 101) (Fin 4) (Fin 4) ι κ :=
    ⟨S.ψ,S.norm_ψ,fun x => S.alice (i x),fun y => S.bob (j y)⟩
  let f (u v) := 1 - Law.score (pad i j H) S.corr u v
  have nn u v : 0 ≤ f u v :=
    sub_nonneg.mpr ((pad i j H).winSum_mem S.corr_isProb u v).2
  have e (x y) : f (i x) (j y) = 1 - Law.score H T.corr x y := by
    simp only [f,Law.score,pad,Function.leftInverse_invFun i.injective x,
      Function.leftInverse_invFun j.injective y]
    rfl
  have hsum := (sum_le_sum (s:=univ) fun x _ => part_sum j (f (i x)) (nn _)).trans
    (part_sum i (fun u => ∑ v, f u v) fun u => sum_nonneg fun v _ => nn u v)
  simp only [e] at hsum
  rw [losses H w,losses (pad i j H) (fun _ _ => rfl)] at hsum
  norm_num only [Fintype.card_fin,Nat.cast_ofNat] at hsum
  linarith only [hsum,(H.le_qValue T).trans h]

private def ix : Fin 121 ↪ Fin 128 := Fin.castLEEmb (by decide)
private def iy : Fin 101 ↪ Fin 128 := Fin.castLEEmb (by decide)

/-- Input game at the exact alphabet sizes used in the circuit. -/
def G := pad ix iy Ticket.spec.game.toGame

private def leftQ : Fin 128 → Fin 121 := Function.invFun ix
private def rightQ : Fin 128 → Fin 101 := Function.invFun iy

/-- The original mirrors answer each padded question as its old question. -/
theorem perfect : Mirrors G.V := by
  obtain ⟨Z,D,_,S,l,r,f,g,k⟩ := ticket_mirrors
  exact ⟨Z,D,_,S,l ∘ leftQ,r ∘ rightQ,
    f ∘ leftQ,g ∘ rightQ,fun _ _ => k _ _⟩

/-- The old comparison alphabet suffices on the padded pairs. -/
theorem summary :
    ∃ f g : Fin 128 → Fin 128 → Fin 4 → Label,
      ∀ x y a b, G.V x y a b = true ↔ f x y a = g x y b := by
  choose f g e using Ticket.ticket_summary.2.2
  exact ⟨fun x y => f (leftQ x) (rightQ y),
    fun x y => g (leftQ x) (rightQ y),fun _ _ => e _ _⟩

/-- A 277-bit gap suffices before taking the quadratic power. -/
theorem gap : G.qValue ≤ 1 - (1/2:ℝ)^277 :=
  pad_gap ix iy _ Ticket.ticket_summary.2.1 Ticket.q_bound

/-- Total weight on the seven-bit question pairs. -/
theorem total : G.total = 16384 := by
  norm_num [Game.total,show ∀ x y, G.w x y = 1 from fun _ _ => rfl]

/-- Padded questions are independent and uniform. -/
theorem free : Free G := by
  intro x y
  rw [Game.μ,show G.w x y = 1 from rfl,total]
  norm_num [Draw.uniform]

end Seed

end

/-! costfirst.tex sec:intermediate. Explicit gap margin with the true seven-bit Ticket input. -/
open Signal ScalePrice.Channel Connes.Dinur Connes.Dinur.Bridge Connes.Dinur.BridgeJoin
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder Classical
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

set_option exponentiation.threshold 4096
namespace Seed

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (d : Projection F F (Fin 128))

/-- Evaluation sites of the first quadratic step. -/
abbrev Domain (F : Type) := Site (Fin 16) F
/-- Full quadratic address alphabet of the first step. -/
abbrev Addr (F : Type) := Address (Fin 16) F F

omit [Field F] [DecidableEq F] in
/-- The first power has 171 field symbols per question. -/
theorem size : Fintype.card (Addr F) = Fintype.card F ^ 171 := by
  rw [address_card,Fintype.card_fin]
  rw [show Nat.choose (16+2) 2 = 153 by decide,← pow_add,← pow_succ']

omit [DecidableEq F] in
/-- Uniform independent addresses have a perfect commuting strategy with all mirrors. -/
theorem mirrors : Mirrors (powered d d (Fin 16) G).V :=
  mirrored G perfect (word (M:=Fin 16) d) (word (M:=Fin 16) d)

/-- The first quadratic power needs only the .999 rejection margin used
in the recovery argument. -/
theorem margin (q : Fintype.card F = 2^18) :
    (powered d d (Fin 16) G).qValue ≤ 1-999/1000 := by
  have ht : G.total ≠ 0 := by rw [total]; norm_num
  obtain ⟨f,g,e⟩ := summary
  have cmp : Comparison G := ⟨Label,inferInstance,f,g,e⟩
  refine quadratic (M:=Fin 16) d d free cmp ht gap (by positivity)
    (r:=99/100) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [q,Fintype.card_fin]
  norm_num

end Seed

end MIPStar.GapFormal.Power
