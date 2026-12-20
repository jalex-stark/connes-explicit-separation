import Connes.GapFormal.BookClaims

/-! Dinur/paper/costdirect.tex. Discharge the prefix and endpoint
sampling conditions from collision bounds and the local checks. -/
noncomputable section
namespace MIPStar.GapFormal.ScalePrice.Wire
open Signal Moving Connes.Dinur SecantRun Finset
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
open scoped Classical

variable {X Y F : Type} [Fintype X] [Fintype Y] [Fintype F]
variable [Nonempty F]

namespace Protocol
variable (e : Protocol X Y F)

variable {L I J : Type} [Fintype I] [Fintype J] [DecidableEq F]
  (d : Decoder.Addresses X Y L L I J Weight F)

variable (b : e.Book d)
/-- The concrete line tests satisfy the required endpoint comparison rules (sec:direct). -/
def pointTest : (e.sampler d).PointTest (e.claims d b) e.verify where
  value := e.point
  law i v := by
    simp only [sampler,Sampler.loc,localTests,together,data,Draw.map_E,Draw.bind_E,
      Draw.product_E,Draw.const]
    rfl
  pair i r x y hx hy := by
    obtain ⟨w,hw,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hx
    obtain ⟨v,hv,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hy
    intro a c h
    exact congrArg (e.last i r.1) (e.compare_line hw hv h)
  check i r x hx := by
    obtain ⟨w,hw,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hx
    exact fun a c h => e.compare_full (i:=i) (r:=r) hw h
  reverse i r x hx := by
    obtain ⟨w,hw,rfl⟩ := preimage (p:=e.lines r.1) (f:=line (front i)) hx
    exact fun a c h => (e.compare_full (i:=i) (r:=r) hw (e.swap h)).symm

omit [Fintype X] [Fintype Y] [Nonempty F] [DecidableEq F] in
/-- Identify the prefix comparison with the two public fields and their independent tag
(sec:direct). -/
lemma matching (i : Pair X Y) (j : Fin 18) (u : Point F) (z : Packet F)
    {a c} (h : e.verify (full i (join j u z)) (short i j (past j u)) a c) :
    triple j a = HS.jointLabel (HS.fields e.total
      (fun v : Point F => e.eval (v j))) e.hash z c.2.2.2 := by
  have hv := e.compare_prefix (i:=i) (r:=join j u z) (j:=j) (a:=a) (c:=c)
    (by rwa [past_join])
  rw [fields,now] at hv
  exact hv

/-- Build the prefix test family from the two verified collision bounds (sec:direct). -/
def prefixTests (h : HS.Collision (Draw.uniform F) e.eval W.rootError)
    (g : HS.Collision (Draw.uniform Index) e.hash W.collision) :
    (e.sampler d).PrefixRules (e.claims d b) e.verify
      (Report F) (Point F) (Point F) Index Nine where
  past := Draw.uniform _
  future := Draw.uniform _
  key := Draw.uniform _
  join := join
  law := merged
  prev i j u := short i j (past j u)
  same i j u z := congrArg (short i j) (past_join j u z)
  total := e.total
  eval j v := e.eval (v j)
  tag := e.hash
  roots j := by
    intro x y hn
    rw [present j (fun z => if e.eval z x = e.eval z y then 1 else 0)]
    exact h x y hn
  list := g
  report _ _ _ a := a.2.2.2
  trueP i j u := b.reports i j (past j u)
  inEq i j u z := by
    funext l
    simp only [claims,b.before,past_join]
  outEq i j u z := by
    funext l
    simp only [claims,b.after,past_join,now]
  readHash _ _ j a := a.2.2.1.2 j
  matched i j u z _ _ := e.matching i j u z
  opposite i j u z _ _ h := (e.matching i j u z (e.swap h)).symm

end Protocol
#print axioms Protocol.pointTest
#print axioms Protocol.prefixTests
end MIPStar.GapFormal.ScalePrice.Wire
