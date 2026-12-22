import SmallTable
import ReducedResults

/-!
Paper §§1–2. Retain the precise shifted intervals and the two
intermediate upper endpoints from the text.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Paper

def signedP (t : ℤ) := (2*t^3+t)/3

theorem scale_signed (t : ℤ) : 3*signedP t = 2*t^3+t := by
  have div : (3:ℤ) ∣ 2*t^3+t := by
    have h (x : ℕ) : 3*(octahedral x:ℤ) = 2*(x:ℤ)^3+x := by
      exact_mod_cast oct_scale x
    rcases le_total 0 t with ha|ha
    · exact ⟨t.toNat |> octahedral,by rw [h,Int.toNat_of_nonneg ha]⟩
    · refine ⟨-(octahedral (-t).toNat:ℤ),?_⟩
      rw [mul_neg,h,Int.toNat_of_nonneg (by omega : 0 ≤ -t)]
      ring
  exact Int.mul_ediv_cancel' div

theorem pair_identity (c x : ℤ) :
    signedP (c+x) + signedP (c-x) = 2*signedP c + 4*c*x^2 := by
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  rw [mul_add,mul_add,scale_signed,scale_signed,mul_left_comm 3 2,scale_signed]
  ring

def InQ (k n : ℕ) := ∃ t : Fin k → ℕ, n = ∑ j, shifted (t j)
def IntervalQ (k L V : ℕ) := ∀ n, L ≤ n → n ≤ V → InQ k n

theorem extend {k L V a : ℕ} (h : IntervalQ k L V) (gap : 2*a*(a+1) ≤ V-L) :
    IntervalQ (k+1) L (V+shifted a) := by
  by_cases hLV : L≤V
  · have pos : ∀ n, L+k ≤ n → n ≤ V+k → Positive k n := by
      intro n hl hu
      have e := (shift_iff k (n-k)).mpr (h (n-k) (by omega) (by omega))
      rwa [Nat.sub_add_cancel (by omega : k≤n)] at e
    have e := extend_positive pos a (by omega)
    intro n hl hu
    apply (shift_iff ..).mp
    have b : 1≤octahedral (a+1) := mono_oct (x:=1) (by omega)
    unfold shifted at hu
    exact e _ (by omega) (by omega)
  · have ha : a=0 := by
      have : 2*a*(a+1) = 0 := by omega
      rcases mul_eq_zero.mp this with z|z
      · omega
      · omega
    subst a
    intro n hl hu
    change n ≤ V+0 at hu
    omega

private theorem from_stats {k l c n : ℕ} (h : Omissions.Stats shifted k c l)
    (lo : l<n) (hi : n<16384) : InQ k n := by
  obtain ⟨s,m,_,b,_⟩ := h
  by_contra hn
  exact lo.not_ge (b n ((m n).mpr ⟨hi,hn⟩))

theorem small :
    IntervalQ 5 14169 (2^38-1) ∧ IntervalQ 6 1503 14168 ∧ IntervalQ 7 244 1502 ∧
    ¬InQ 7 243 ∧ (∀ n : ℕ, n ≤ 250 → ∃ t : Fin 7 → ℕ, n = ∑ i, octahedral (t i)) := by
  refine ⟨?_,?_,?_,?_,fun _ hi => small_zero hi⟩
  · intro n hl hu
    exact (shift_iff ..).mp (Bands.all_five (n+5) (by omega) (by omega))
  · intro n hl hu
    exact from_stats Omissions.shifted_stats_6 hl (by omega)
  · intro n hl hu
    exact from_stats Omissions.shifted_stats_7 hl (by omega)
  · exact fun h => sharp ((shift_iff ..).mpr h)

theorem six_interval : IntervalQ 6 1503 33968660390076086 := by
  intro n hl hu
  by_cases h : n ≤ 14168
  · exact small.2.1 n hl h
  exact extend (a:=370727) small.1 (by decide) n (by omega) hu

theorem seven_interval : IntervalQ 7 244 1475643280855662681412604 := by
  intro n hl hu
  by_cases h : n ≤ 1502
  · exact small.2.2.1 n hl h
  exact extend (a:=130323942) six_interval (by decide) n (by omega) hu

theorem small_range :
    (∀ n : ℕ, 251 ≤ n → n ≤ 1475643280855662681412611 → Positive 7 n) ∧
    exceptions.card = 85 ∧ (∀ n, n ∈ exceptions ↔ 1 ≤ n ∧ n ≤ 250 ∧ ¬Positive 7 n) := by
  refine ⟨?_,exception_count,exception_iff⟩
  intro n hl hu
  have h := (shift_iff 7 (n-7)).mpr (seven_interval _ (by omega) (by omega))
  rwa [Nat.sub_add_cancel (by omega : 7 ≤ n)] at h

theorem cutoff_quotient :
    2^80 = octahedral (2^26) +
      2*(octahedral (3*2^24) + octahedral (3*2^24) + octahedral (4*2^24)) +
      4*2^24*3940649673949182 ∧
    3940649673949182 = 3*32034901^2+3*16950369^2+4*18^2 := by
  decide +kernel

end Octahedral.Paper
