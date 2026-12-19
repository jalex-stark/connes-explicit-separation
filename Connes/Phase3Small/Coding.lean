import Connes.Phase3Small.Sound

/-! A code can use any alphabet and any padding. The round trip must
preserve the outer digit, the designated inner class and the relevant
payload symbol on occupied slots. The commuting proof uses only these
local requirements. -/
namespace MIPStar.Connes.Phase3Small
open Square Amplify Crown
open Double (Readout Reply Good bits)
open Shard (Sheet)
open Frame (check played total)
variable {n m l t : ℕ} (w : Frame) (s : Sheet n m)

/-- Local decoders and a witness for every required encoding. -/
structure Code (l t : ℕ) where
  a : Readout l
  b : Readout t
  encA : J → Reply → Fin l
  encB : J → Reply → Fin t

namespace Code
variable (e : Code l t) (c : Weft.Play n m)

def leftOK : Prop :=
  ∀ (x : J) (i a u : I),
    let v := e.a x (e.encA x (i,a,u))
    v.1 = i ∧ w.left (x,i) a = w.left (x,i) v.2.1 ∧
    (s.p.left ((x,i),a) = none ∨ s.read ((x,i),a) u = s.read ((x,i),a) v.2.2)

def rightOK : Prop :=
  ∀ (y : J) (j b v : I),
    let u := e.b y (e.encB y (j,b,v))
    u.1 = j ∧ w.right (y,j) b = w.right (y,j) u.2.1 ∧
    (s.p.right ((y,j),b) = none ∨ v = u.2.2)

instance : Decidable (leftOK w s e) := by unfold leftOK; infer_instance
instance : Decidable (rightOK w s e) := by unfold rightOK; infer_instance

def predicate (x y : J) (a : Fin l) (b : Fin t) : Bool :=
  check w (s.board c) x y (e.a x a) (e.b y b)

/-- The executable table on the two compressed alphabets. -/
def game : CGame := table (fun _ _ => 1) (predicate w s e c)
theorem count : (game w s e c).weights.length = 9 := table_size _ _

theorem weight (x y : J) : (game w s e c).toGame.w x y = 1 := by
  change ((table (fun _ _ => 1) (predicate w s e c)).weight x y : ℝ) = _
  rw [table_weight,Nat.cast_one]

theorem amount :
    (game w s e c).toGame.total = (played w (s.board c) e.a e.b).total := by
  rw [total]
  change (∑ x : J, ∑ y : J, (game w s e c).toGame.w x y) = _
  simp only [weight]
  norm_num [J]

noncomputable def labels :
    Labels (played w (s.board c) e.a e.b) (game w s e c).toGame where
  x := Equiv.refl _
  y := Equiv.refl _
  a := Equiv.refl _
  b := Equiv.refl _
  law x y := by rw [Game.μ,Game.μ,amount,weight]; rfl
  accept x y u v := by
    change (table (fun _ _ => 1) (predicate w s e c)).toGame.V x y u v = _
    rw [table_accept]
    rfl

variable {w s e c}

theorem preserves (ha : leftOK w s e) (hb : rightOK w s e) (x y : J) (a b : Reply)
    (h : (played w (s.board c) e.a e.b).V x y (e.encA x a) (e.encB y b) = false) :
    Double.check w.w (s.p.board c) x y a b = false := by
  rcases a with ⟨i,u,f⟩
  rcases b with ⟨j,v,g⟩
  apply Bool.eq_false_iff.mpr
  intro good
  simp only [Double.check,Double.test,Bool.and_eq_true,decide_eq_true_eq] at good
  obtain ⟨ha₁,ha₂,ha₃⟩ := ha x i u f
  obtain ⟨hb₁,hb₂,hb₃⟩ := hb y j v g
  apply Bool.false_ne_true
  rw [← h]
  simp only [played,check,ha₁,hb₁,Bool.and_eq_true,decide_eq_true_eq,
    Frame.test]
  refine ⟨good.1,u,v,ha₂,hb₂,good.2.1,?_⟩
  rw [Sheet.board,decide_eq_true_eq]
  rcases ha₃ with t|t
  · exact ⟨_,rfl,by simp [Double.Plan.board,t]⟩
  refine ⟨f,t,?_⟩
  rcases hb₃ with z|z
  · simp [Double.Plan.board,z]
  rw [← z]
  exact good.2.2

/-- Compression preserves the commuting win. -/
theorem co [NeZero n] [NeZero m] (ha : leftOK w s e) (hb : rightOK w s e)
    {G : Type} [Group G] {j : G} (hj : j ≠ 1) (hc : ∀ g : G, j*g = g*j) (h : Good c) :
    (game w s e c).coValue = 1 := by
  change (game w s e c).toGame.coValue = 1
  rw [← (labels w s e c).co_eq]
  obtain ⟨E,_,_,_,S,hS⟩ := Double.full w.w s.p hj hc h
  apply Nine.regroup S e.encA e.encB _ (by rw [total]; norm_num)
  intro x y u v bad
  exact hS x y u v (preserves ha hb x y u v bad)

/-- The quantitative game statement including both minimum question counts. -/
theorem close [NeZero l] [NeZero t] {r b : ℕ} (z : w.Centers) (a : Valid s w c)
    (f : Weft.Forces c b) (h : ¬ Witness (tiny r)) (win : (game w s e c).coValue = 1) :
    Duo.Result (game w s e c) l t (bits r b) := by
  have q : (game w s e c).qValue ≤ 1 - tiny (bits r b) := by
    change (game w s e c).toGame.qValue ≤ _
    rw [← (labels w s e c).q_eq]
    exact sound z a _ _ f h
  refine ⟨?_,rfl,rfl,rfl,rfl,count w s e c,win,q,q.trans_lt
    (sub_lt_self _ (tiny_pos _)),?_⟩
  · by_contra bad
    exact zero_ne_one ((CGame.coValue_eq_zero_of_not_isValid bad).symm.trans win)
  · intro D hd g
    obtain ⟨x,y,_⟩ := Binary.necessary D hd g
    exact ⟨x,y⟩

#print axioms co
#print axioms close
end Code
end MIPStar.Connes.Phase3Small
