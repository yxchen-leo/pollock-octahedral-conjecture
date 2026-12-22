import GridCatalog
import GridBits

/-! Decoding admissibility and the selected low-precision masks. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


def vi (wd : ℕ) := 2^dex wd
def wi (wd : ℕ) := 2^(25-dex wd)
def qi (wd : ℕ) := 3^bex wd
def scale (wd : ℕ) := wi wd * qi wd
def shift (wd : ℕ) := nj wd * wi wd
def dp (wd : ℕ) := pick wd 49 15
def da (wd : ℕ) := pick wd 53 511
def prec (wd : ℕ) := pick wd 62 15
def binTarget (wd : ℕ) := pick wd 66 255

theorem one_shift (d : ℕ) : Nat.shiftLeft 1 d = 2^d := by
  change 1 <<< d = _
  rw [Nat.shiftLeft_eq,one_mul]

theorem start2 (i : ℕ) : start 2 i + 1 = 2^i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [start,pow_succ]; omega

theorem start3 (j : ℕ) : 2*start 3 j + 1 = 3^j := by
  induction j with
  | zero => rfl
  | succ i ih => rw [start,pow_succ]; omega

theorem width2 {i u : ℕ} (h : i ≤ 8) : start 2 i + u%2^i < 511 := by
  have b := start_bound 2 h
  have c := Nat.mod_lt u (show 0 < 2^i by positivity)
  exact (Nat.add_lt_add_left c _).trans_le b

theorem width3 {j u : ℕ} (h : j ≤ 5) : start 3 j + u%3^j < 364 := by
  have b := start_bound 3 h
  have c := Nat.mod_lt u (show 0 < 3^j by positivity)
  exact (Nat.add_lt_add_left c _).trans_le b

structure Admitted (wd : ℕ) : Prop extends Fields wd where
  positive : 0 < fmin (chosen wd).f
  dyadic : dex wd ≤ 25
  triadic : bex wd ≤ 13
  shift_le : shift wd ≤ 402653184
  size : fmax (chosen wd).f * scale wd ≤ 122683392
  prec_le : prec wd ≤ 8
  dp_le : dp wd ≤ 9
  min1 : prec wd ≤ dex wd + 1
  min2 : prec wd ≤ 27 - dex wd
  parity : 2 ∣ nj wd
  stable : 4*2^prec wd ∣ nj wd * 2^dp wd
  binary : nj wd * da wd ≡ (2*tot (chosen wd).f+12*binTarget wd)*qi wd
    [MOD 4*2^prec wd]
  mark : (chosen wd).two.testBit (start 2 (prec wd) + binTarget wd%2^prec wd) = true

theorem decode {wd : ℕ} (h : admissible wd) : Admitted wd := by
  simp only [admissible,Bool.and_eq_true,Nat.ble_eq,one_shift] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨idx,hpos⟩,d⟩,b⟩,lim⟩,mx⟩,hl⟩,pl⟩,hl1⟩,hl2⟩,par⟩,stab⟩,eq⟩,hit⟩ := h
  have row := fields idx
  refine ⟨row,?_,d,b,lim,?_,hl,pl,hl1,hl2,?_,?_,?_,?_⟩
  · rw [← row.lo]; exact hpos
  · rw [← row.hi]; exact mx
  · apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.and_one_is_mod]
    exact eq_test par
  · apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.shiftLeft_eq]
    exact eq_test stab
  · rw [← row.u]; exact eq_test eq
  · rw [← row.b2,bit_window _ _ _ _ (width2 (i:=prec wd) (u:=binTarget wd) hl),← bit_one]
    have en : 52+(start 2 (prec wd)+binTarget wd%2^prec wd) =
        51+2^prec wd+binTarget wd%2^prec wd := by
      have := start2 (prec wd)
      omega
    rw [en]
    exact eq_test hit

theorem triadic_mark {wd j m : ℕ} (row : Fields wd) (hj : j ≤ 5)
    (h : pick (item wd) (563+((3^j) >>> 1)+m%3^j) 1 = 1) :
    (chosen wd).three.testBit (start 3 j + m%3^j) = true := by
  rw [← row.b3,bit_window _ _ _ _ (width3 hj),← bit_one]
  have e : (3^j) >>> 1 = start 3 j := by
    rw [Nat.shiftRight_eq_div_pow,← start3 j]
    omega
  rwa [e,add_assoc] at h

theorem scale_eq {wd : ℕ} (d : dex wd ≤ 25) : wi wd * vi wd = 33554432 := by
  rw [wi,vi,← pow_add,Nat.sub_add_cancel d]
  decide

end Octahedral.Grid
