import GridDerivative

/-!
Expanding a seven-bit derivative into the four possible nine-bit
classes. All 50 columns of every possible derivative are required.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def query (X n : ℕ) := 50*((6*X^2+1)%512) + n

private def targetRow (x : ℕ) :=
  Nat.beq (pick target (query x 0) (spanBits 50)) (spanBits 50)

private theorem targetRows : (List.range 512).all targetRow = true := by decide +kernel

theorem target_hit {X n : ℕ} (lt : n<50) : target.testBit (query X n) = true := by
  have h := List.all_eq_true.mp targetRows (X%512)
    (List.mem_range.mpr (Nat.mod_lt X (by decide)))
  have e : (6*(X%512)^2+1)%512=(6*X^2+1)%512 :=
    (((Nat.mod_modEq X 512).pow 2).mul_left 6).add_right 1
  have u := eq_test h
  have r := bit_window target (query (X%512) 0) 50 n lt
  rw [u,span_eq,Nat.testBit_two_pow_sub_one,decide_eq_true lt,query,e,add_zero] at r
  exact r.symm

private theorem offset_hit {v a d b n : ℕ} (hv : v<2^50) (hn : n<50)
    (h : ((v <<< (50*a)) <<< (50*d)).testBit (50*b+n)) :
    b=a+d ∧ v.testBit n = true := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,f,k⟩ := h
  have bound : 50*b+n-50*d-50*a<50 := by
    by_contra! g
    have lt : v < 2^(50*b+n-50*d-50*a) := hv.trans_le (Nat.pow_le_pow_right (by decide) g)
    rw [Nat.testBit_lt_two_pow lt] at k
    contradiction
  rw [show 50*b+n-50*d-50*a=n by omega] at k
  exact ⟨by omega,k⟩

theorem states_sound {t n X : ℕ} (hn : n<50) (hit : (states t).testBit (query X n)) :
    CompatibleA t X ∧ (requested t).testBit n = true := by
  let b := (6*X^2+1)%512
  let a := residueA t
  let u := requested t <<< (50*a)
  have hv : requested t < 2^50 := pick_lt t 70 50
  have zero (e : u.testBit (50*b+n)) : b=a ∧ (requested t).testBit n = true := by
    exact offset_hit (a:=a) (b:=b) (d:=0) hv hn (by simpa only [Nat.mul_zero,
      Nat.shiftLeft_zero] using e)
  change (bif Nat.beq (exactA t) 1 then u else bif Nat.ble a 127 then
    u ||| (u <<< 6400) ||| (u <<< 12800) ||| (u <<< 19200) else 0).testBit (50*b+n) = true at hit
  have small (g : b%128 = a%128) : 6*X^2+1 ≡ residueA t [MOD 128] := by
    exact ((Nat.mod_modEq (6*X^2+1) 512).symm.of_dvd (by decide : 128 ∣ 512)).trans g
  rcases hit_cond hit with ⟨_,h⟩|⟨e,h⟩
  · obtain ⟨r,k⟩ := zero h
    exact ⟨⟨small (by rw [r]),fun _ => (Nat.mod_modEq _ 512).symm.trans (show b ≡ a [MOD 512] by rw [r])⟩,k⟩
  obtain ⟨_,h⟩ := hit_guard h
  have ne : exactA t ≠ 1 := by intro r; rw [r] at e; contradiction
  suffices b%128=a%128 ∧ (requested t).testBit n = true from
    ⟨⟨small this.1,fun r => (ne r).elim⟩,this.2⟩
  rcases hit_or h with h|h
  · rcases hit_or h with h|h
    · rcases hit_or h with h|h
      · obtain ⟨r,k⟩ := zero h
        exact ⟨by rw [r],k⟩
      · obtain ⟨r,k⟩ := offset_hit (a:=a) (b:=b) (d:=128) hv hn h
        exact ⟨by omega,k⟩
    · obtain ⟨r,k⟩ := offset_hit (a:=a) (b:=b) (d:=256) hv hn h
      exact ⟨by omega,k⟩
  · obtain ⟨r,k⟩ := offset_hit (a:=a) (b:=b) (d:=384) hv hn h
    exact ⟨by omega,k⟩

end Octahedral.Grid
