import Connes.GapFormal.EncodingSource

/-! Dinur/paper/costscaleprice.tex, sec:scaleprice.
The 4,048-trial construction with its actual question and answer alphabets. -/
noncomputable section
namespace MIPStar.GapFormal
open ScalePrice
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048

/-- A single trial using the sec:scaleprice marginal, with no conditional estimates left. -/
theorem scale_price_trial : HasTrial := by
  obtain ⟨F,K,_,_,_,_,_,_,w,s⟩ := Feed.exists_front
  exact Codes.from_cubic_trial (Encoding.source w s) (Encoding.widths w)

/-- Keep the actual 4,048-fold product, the four-tail price and the capped integer table
together. The question cap before the overflow flag is 2,060,302 in sec:scaleprice. -/
theorem scale_price_trials :
    ∃ (X D : Type) (_ : Fintype X) (_ : Fintype D)
      (G : Game X X D D) (c : Signal.Codec ScalePrice.widths X D)
      (s : ScalePrice.Slot G c c),
      let C := s.packet 4048 2060302 1268503
      (G.pow 4048).qValue ≤ 4992542905/9998852543 ∧ C.coValue = 1 ∧
      C.qValue ≤ 4992542905/9998852543 + 4 * Real.exp (-(87/10)) ∧
      C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 := by
  obtain ⟨X,D,fx,fd,G,c,n,s,u⟩ := scale_price_trial
  have t := s.packed tails u
  rw [show 2060302+1 = (2060303:ℕ) by rfl] at t
  obtain ⟨co,q,hx,hy,ha,hb⟩ := t
  have r := q.trans_lt cutoff
  exact ⟨X,D,fx,fd,G,c,s,u,co,q,r,r.trans (by norm_num),
    hx,hy,ha,hb,scale_caps (s.packet 4048 2060302 1268503) hx hy ha hb⟩

/-- Scale Price, including separate byte rounding for all four messages. The two questions each
include the overflow flag. The two answer caps count only what is sent in this play, including
any padding (sec:scaleprice). -/
theorem scale_price_bytes :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧ C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧
      messageBits C ≤ 6657612 ∧ messageBytes C ≤ 832202 := by
  obtain ⟨X,D,_,_,G,c,s,_,co,_,h⟩ := scale_price_trials
  exact ⟨s.packet 4048 2060302 1268503,co,h⟩

/-- Scale Price, sec:scaleprice. Total communication is the sum of the four
independently rounded binary logarithms of the finite message cardinalities. -/
theorem scale_price :
    ∃ C : CGame, C.coValue = 1 ∧ C.qValue < 499978/1000000 ∧ C.qValue < 1/2 ∧
      C.nX ≤ 2^2060303 ∧ C.nY ≤ 2^2060303 ∧
      C.nA ≤ 2^1268503 ∧ C.nB ≤ 2^1268503 ∧ messageBits C ≤ 6657612 := by
  obtain ⟨C,h,g,q,x,y,a,b,m,_⟩ := scale_price_bytes
  exact ⟨C,h,g,q,x,y,a,b,m⟩

end MIPStar.GapFormal
