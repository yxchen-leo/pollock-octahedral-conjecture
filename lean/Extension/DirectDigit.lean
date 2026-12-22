import DirectFilter

/-!
Exact digit formula for the second traversal, including depth zero
and q=1. With m=3^k the numerator changes by 3m times the quantity
below. The value modulo 3 uses just two residues r,e.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Direct

def step (j w v H m l g h : ℤ) :=
  v^3*l + (j-w)*v^2*g + (4*H*j*v^2-2*j^2*v)*h + 2*j*m*v^2*h^2

def delta (r e H m l g h : ℤ) :=
  l + (r-e)*g + (4*H*r-2*r^2)*h + 2*r*m*h^2

theorem change_exact (U D q j v L G H m l g h : ℤ) :
    num U D q j v (L+m*l) (G+m*g) (H+m*h) =
      num U D q j v L G H + (3*m)*step j (2*U*q) v H m l g h := by
  unfold num step
  ring

theorem step_mod {j w v r e : ℤ} (H m l g h : ℤ)
    (hj : j ≡ v*r [ZMOD 3]) (hw : w ≡ v*e [ZMOD 3]) :
    step j w v H m l g h ≡ v^3 * delta r e H m l g h [ZMOD 3] := by
  have p : step j w v H m l g h ≡ step (v*r) (v*e) v H m l g h [ZMOD 3] := by
    unfold step
    exact ((((((hj.sub hw).mul_right _).mul_right _).add_left _).add
      ((((hj.mul_left _).mul_right _).sub (((hj.pow 2).mul_left _).mul_right _)).mul_right _))).add
      ((((hj.mul_left _).mul_right _).mul_right _).mul_right _)
  rw [show step (v*r) (v*e) v H m l g h=v^3 * delta r e H m l g h by unfold step delta; ring] at p
  exact p

theorem change_digit {j U q v r e : ℤ} (D L G H l g h : ℤ) (k : ℕ)
    (hj : j ≡ v*r [ZMOD 3]) (hw : 2*U*q ≡ v*e [ZMOD 3]) :
    num U D q j v (L+3^k*l) (G+3^k*g) (H+3^k*h) ≡
      num U D q j v L G H + 3^(k+1)*(v^3 * delta r e H (3^k) l g h) [ZMOD 3^(k+2)] := by
  rw [change_exact,show (3:ℤ)*3^k=3^(k+1) by rw [pow_succ'],pow_succ _ (k+1)]
  exact (Int.ModEq.mul_left' (step_mod H _ l g h hj hw)).add_left _

theorem required_digit {m n v : ℤ} (hm : m ≠ 0) (hn : m ∣ n) (hv : IsCoprime 3 v) :
    ∃! d : ℤ, 0 ≤ d ∧ d < 3 ∧ m*3 ∣ n + m*(v^3*d) := by
  obtain ⟨t,rfl⟩ := hn
  have cp : IsCoprime 3 (v^3) := hv.pow_right
  obtain ⟨a,b,bez⟩ := cp
  let d := (-b*t)%3
  have c : d ≡ -b*t [ZMOD 3] := Int.mod_modEq ..
  have e : 3 ∣ t+v^3*d := by
    refine ((c.mul_left (v^3)).add_left t).dvd_iff.mpr ⟨a*t,?_⟩
    linear_combination -t*bez
  have dl : 0≤d := Int.emod_nonneg _ (by decide)
  have dh : d<3 := Int.emod_lt_of_pos _ (by decide)
  refine ⟨d,⟨dl,dh,by rw [← mul_add]; exact (mul_dvd_mul_iff_left hm).mpr e⟩,?_⟩
  rintro x ⟨xl,xh,hx⟩
  rw [← mul_add] at hx
  have hp : 3 ∣ t+v^3*x := (mul_dvd_mul_iff_left hm).mp hx
  have ht := dvd_sub e hp
  rw [add_sub_add_left_eq_sub,← mul_sub] at ht
  have he : x % 3 = d % 3 := Int.modEq_iff_dvd.mpr
    ((show IsCoprime 3 (v^3) from ⟨a,b,bez⟩).dvd_of_dvd_mul_left ht)
  rwa [Int.emod_eq_of_lt xl xh,Int.emod_eq_of_lt dl dh] at he

end Octahedral.Direct
