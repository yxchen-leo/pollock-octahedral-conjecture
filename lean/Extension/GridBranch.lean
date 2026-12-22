import GridArm

/-! Soundness of one-dimensional branches and their nine-way join. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Witness (s : Bundle) (S X E bit : ℕ) : Prop :=
  ∃ wd cap K r Y p m : ℕ, Arm S X E cap K r Y p ∧
    test3 wd cap K r Y p m ∧ (allowed s wd).testBit bit = true

theorem single_sound {s : Bundle} {S X E bit cap K r Y p m i : ℕ}
    (arm : Arm S X E cap K r Y p) (hit : (single s cap K r Y p m i).testBit bit) :
    Witness s S X E bit := by
  cases i with
  | zero => simp [single] at hit
  | succ i =>
    rw [single] at hit
    obtain ⟨h,b⟩ := hit_guard hit
    exact ⟨_,_,_,_,_,_,_,arm,h,b⟩

theorem branch_sound {s : Bundle} {S X E bit cap K r Y p fuel i : ℕ}
    (arm : Arm S X E cap K r Y p) (hit : (runArm s cap Y p fuel K r i).testBit bit) :
    Witness s S X E bit := by
  induction fuel generalizing K r i with
  | zero =>
    change (0 : ℕ).testBit bit = true at hit
    simp at hit
  | succ fuel ih =>
    let w := fetch s.tape 100 (i-16777216)
    let a := pick w 25 33554431
    let b := pick w 50 33554431
    let c := w >>> 75
    let go := runArm s cap Y p fuel
    change (bif Nat.ble i 16777215 then single s cap K r Y p (i >>> 16) (i &&& 65535)
      else go K r (w &&& 33554431) |||
        (bif Nat.beq a 0 then go K r b ||| go K r c else
          go (K*3) r a &&& go (K*3) (r+K*3) b &&& go (K*3) (r+2*(K*3)) c)).testBit bit = true at hit
    rcases hit_cond hit with ⟨_,h⟩|⟨_,h⟩
    · exact single_sound arm h
    rcases hit_or h with h|h
    · exact ih arm h
    rcases hit_cond h with ⟨_,h⟩|⟨_,h⟩
    · rcases hit_or h with h|h <;> exact ih arm h
    obtain ⟨i,hi,lift⟩ := arm_next arm
    obtain ⟨h01,h2⟩ := hit_and h
    obtain ⟨h0,h1⟩ := hit_and h01
    interval_cases i
    · rw [mul_zero,add_zero] at lift
      exact ih lift h0
    · rw [mul_one] at lift
      exact ih lift h1
    · rw [mul_comm (K*3) 2] at lift
      exact ih lift h2

def meet9 (f : ℕ → ℕ → ℕ) :=
  f 0 0 &&& f 0 1 &&& f 0 2 &&& f 1 0 &&& f 1 1 &&& f 1 2 &&&
  f 2 0 &&& f 2 1 &&& f 2 2

theorem meet9_bit {f : ℕ → ℕ → ℕ} {bit i j : ℕ}
    (h : (meet9 f).testBit bit) (hi : i < 3) (hj : j < 3) : (f i j).testBit bit = true := by
  simp only [meet9,Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,k⟩,l⟩,m⟩ := h
  interval_cases i <;> interval_cases j <;> assumption

abbrev Cont := ℕ → ℕ → ℕ → ℕ → ℕ

noncomputable def slot (s : Bundle) (M H P code r n i : ℕ) :=
  runArm s M ((H+M-r)%M) P 100 M (r+M*i) (pick code (25*(3*n+i)) 33554431)

noncomputable def junction (s : Bundle) (next : Cont) (a b c M H P x code i j : ℕ) :=
  let z := (6+x-i-j)%3
  let off := pick code (225+25*(3*i+j)) 65535
  let third := slot s M H P code c 2
  slot s M H P code a 0 i ||| slot s M H P code b 1 j |||
    (bif Nat.beq z 0 then third 0 else bif Nat.beq z 1 then third 1 else third 2) |||
    (bif Nat.beq off 0 then 0 else next (a+M*i) (b+M*j) (c+M*z) off)

theorem group_eq (s : Bundle) (next : Cont) (a b c M H P x code : ℕ) :
    group s next a b c M H P x code = meet9 (junction s next a b c M H P x code) := by
  rfl

private theorem third_choose {f : ℕ → ℕ} {bit k : ℕ} (hk : k < 3)
    (h : (bif Nat.beq k 0 then f 0 else bif Nat.beq k 1 then f 1 else f 2).testBit bit) :
    (f k).testBit bit = true := by
  interval_cases k <;> exact h

theorem group_sound {s : Bundle} {next : Cont} {S X E bit a b c M H P x code i j k : ℕ}
    (hit : (group s next a b c M H P x code).testBit bit)
    (hi : i < 3) (hj : j < 3) (hk : k < 3) (hz : (6+x-i-j)%3=k)
    (ha : Arm S X E M M (a+M*i) ((H+M-a)%M) P)
    (hb : Arm S X E M M (b+M*j) ((H+M-b)%M) P)
    (hc : Arm S X E M M (c+M*k) ((H+M-c)%M) P)
    (ih : ∀ idx, (next (a+M*i) (b+M*j) (c+M*k) idx).testBit bit → Witness s S X E bit) :
    Witness s S X E bit := by
  rw [group_eq] at hit
  have e := meet9_bit hit hi hj
  unfold junction at e
  simp only [hz] at e
  rcases hit_or e with e|e
  · rcases hit_or e with e|e
    · rcases hit_or e with e|e
      · exact branch_sound ha e
      · exact branch_sound hb e
    have b0 := third_choose (f:=slot s M H P code c 2) hk e
    exact branch_sound hc b0
  · rcases hit_cond e with ⟨_,e⟩|⟨_,e⟩
    · simp at e
    · exact ih _ e

end Octahedral.Grid
