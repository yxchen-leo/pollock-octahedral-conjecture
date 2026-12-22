import CompleteSpec
import PaperFinite
import PaperInputs
import PaperMix
import QuaternionDivisor
import GridNormalize

/-!
A second transcription of the numbered statements, in manuscript order.
This module is outside the proof import graph. It can be checked before
the expensive grid computation. Two comparisons use CompleteSpec. The
full build separately compares those specifications with the final proofs.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Octahedral.PaperAlignment
open Transfer

def P (x : ℕ) := x*(2*x^2+1)/3

def SevenPositive (n : ℕ) : Prop :=
  ∃ x : Fin 7 → ℕ, (∀ i, 0 < x i) ∧ n = ∑ i, P (x i)

def Sums (k n : ℕ) : Prop := ∃ x : Fin k → ℕ, n = ∑ i, P (x i)

-- thm:main
theorem main :
    Complete.manuscript_main ↔
      (∀ n, Sums 7 n) ∧
      (∀ n, 251 ≤ n → SevenPositive n) ∧
      (∀ k, (∀ n, Sums k n) ↔ 7 ≤ k) ∧
      (∀ N, (∀ n, N ≤ n → SevenPositive n) ↔ 251 ≤ N) := Iff.rfl

def Q (i : ℕ) := P (i+1)-1
def InSum (k n : ℕ) := ∃ t : Fin k → ℕ, n = ∑ i, Q (t i)
def Band (k L V : ℕ) := ∀ n, L ≤ n → n ≤ V → InSum k n

-- lem:extend
theorem extend {k L V a : ℕ} (h : Band k L V) (bound : 2*a*(a+1) ≤ V-L) :
    Band (k+1) L (V+Q a) := Paper.extend h bound

-- lem:small
theorem small :
    Band 5 14169 (2^38-1) ∧ Band 6 1503 14168 ∧ Band 7 244 1502 ∧
    ¬InSum 7 243 ∧ (∀ n, n ≤ 250 → Sums 7 n) := Paper.small

-- prop:small
theorem small_range :
    (∀ n, 251 ≤ n → n ≤ 1475643280855662681412611 → SevenPositive n) ∧
    exceptions.card = 85 ∧ (∀ n, n ∈ exceptions ↔ 1 ≤ n ∧ n ≤ 250 ∧ ¬SevenPositive n) :=
  Paper.small_range

-- thm:JP
theorem jones_pall {f : Triple} (mem : f ∈ Seven.tableI) (n : ℕ)
    (localRep : ∀ (p : ℕ) [Fact p.Prime], ∃ x y z : ℤ_[p],
      f.1*x^2 + f.2.1*y^2 + f.2.2*z^2 = (n : ℤ_[p])) :
    ∃ x y z : ℤ, (n : ℤ) = f.1*x^2 + f.2.1*y^2 + f.2.2*z^2 :=
  Paper.jones_pall mem n localRep

def Test (h : ℕ) (g : Triple) (D m r : ℕ) : Prop :=
  ∀ t : ℕ, t<D → t%m=r%m → ∃ x y z : ℕ, x<D ∧ y<D ∧ z<D ∧
    (h*(g.1*x^2+g.2.1*y^2+g.2.2*z^2))%D=t

-- def:local
theorem all_lifts (h : ℕ) (g : Triple) (p m j r : ℕ) :
    Grid.Lifts h g (p^(m+1+eps p)) (p^j) r ↔
      Test h g (p^(m+1+(if p=2 then 3 else 1))) (p^j) r := Iff.rfl

-- lem:square
theorem unit_square {p : ℕ} [Fact p.Prime] (z : ℤ_[p])
    (unit : PadicInt.toZModPow (if p=2 then 3 else 1) z = 1) :
    ∃ x : ℤ_[p], x^2=z := PadicBridge.unit_square z unit

def ThreeTests (h : ℕ) (g : Triple) (n : ℕ) :=
  Test h g (2^12) (2^8) n ∧ Test h g (3^7) (3^5) n ∧ Test h g (5^3) 5 n

-- lem:regular
theorem regular {g : Triple} {h n : ℕ} (mem : g ∈ listed)
    (div : h ∣ 2^8*3^5) (good : ThreeTests h g n) :
    ∃ x y z : ℤ, (n : ℤ) = h*(g.1*x^2 + g.2.1*y^2 + g.2.2*z^2) :=
  Paper.regular_tests mem div good

def Scales (f : Fin 3 → ℕ) (h : ℕ) (g : Triple) : Prop :=
  g ∈ listed ∧ h ∣ 2^8*3^5 ∧
  ∃ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℕ),
    ∀ i, 0 < b i ∧ f (σ i) * (b i)^2 = h * ![g.1,g.2.1,g.2.2] i

def Accepts (f : Fin 3 → ℕ) (r : ℕ) : Prop :=
  ∃ (h : ℕ) (g : Triple), Scales f h g ∧ ThreeTests h g r

-- def:compatible
theorem compatible (f : Fin 3 → ℕ) (r h : ℕ) (g : Triple) :
    (Paper.Compatible f h g ↔ Scales f h g) ∧
    (Paper.Admissible f r ↔ Accepts f r) :=
  ⟨Iff.rfl, Paper.admissible_iff⟩

-- cor:local
theorem local_corollary {f : Fin 3 → ℕ} {n : ℕ}
    (pass : Accepts f (n%(2^8*3^5*5))) :
    ∃ X : Fin 3 → ℤ, (n : ℤ) = ∑ i, (f i : ℤ)*(X i)^2 :=
  Paper.local_corollary (Paper.admissible_iff.mpr pass)

-- ex:mix
theorem mixed :
    Grid.Matches ⟨(4,6,9),0,0,0⟩ ⟨2,(2,3,18),(1,1,2)⟩ ∧
    Grid.Matches ⟨(6,9,4),0,0,0⟩ ⟨3,(2,3,12),(1,1,3)⟩ ∧
    Test 2 (2,3,18) (3^7) (3^5) 1 ∧ Test 2 (2,3,18) (5^3) 5 1 ∧
    Test 3 (2,3,12) (2^12) (2^8) 1 ∧ (¬∃ x y z : ℤ, 1 = 4*x^2+6*y^2+9*z^2) ∧
    IsLeast {v : ℤ | 0<v ∧ ∃ x y z : ℤ, v=4*x^2+6*y^2+9*z^2} 4 := by
  obtain ⟨m₁,m₂,a,b,c,d⟩ := Paper.mixed_profiles
  refine ⟨m₁,m₂,?_,?_,?_,d,⟨by decide,1,0,0,by decide⟩,?_⟩
  · exact (Grid.scaled_iff (h:=2) (f:=(2,3,18)) (r:=1) (d:=2187) (m:=243)
      (by decide) (by decide)).mpr a
  · exact (Grid.scaled_iff (h:=2) (f:=(2,3,18)) (r:=1) (d:=125) (m:=5)
      (by decide) (by decide)).mpr b
  · exact (Grid.scaled_iff (h:=3) (f:=(2,3,12)) (r:=1) (d:=4096) (m:=256)
      (by decide) (by decide)).mpr c
  · rintro _ ⟨pos,x,y,z,rfl⟩
    have hx := sq_nonneg x
    have hy := sq_nonneg y
    have hz := sq_nonneg z
    have h : 1 ≤ x^2+y^2+z^2 := by omega
    omega

def R : ℕ := 2^25
def B : ℕ := 2^8*3^5*5
def C : ℕ := R*3^13
def D₀ : ℕ := 12*B*C

def Parameters (y z s x e w J c a r : ℕ) (f : Fin 3 → ℕ) : Prop :=
    0 < w ∧ w ∣ C ∧
    (∀ i, 0 < f i ∧ f i ≤ 240 ∧ f i*w ≤ 117*R/32) ∧
    IsLeast (Set.range f) a ∧ r < B ∧ Accepts f r ∧
    z+1 ≤ J ∧ J+c = y+z ∧
    (c+1)^3 + 2*(∑ i, f i^3)*w^3 + 2^29 ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3 + (2*(∑ i, f i^3)+6*a^3)*w^3 ∧
    J*(6*x^2+1)+2*J^3*s^2 ≡ 24*R*e + 6*x*J^2*s +
      4*(∑ i, f i^3)*w^3*s^2 + 2*(∑ i, f i)*w + 12*w*r [MOD 12*w*B]

def Entry (y z s x e : ℕ) : Prop :=
  ∃ (w J c a r : ℕ) (f : Fin 3 → ℕ), Parameters y z s x e w J c a r f

private theorem entry_iff (y z s x e : ℕ) :
    Paper.Witness y z s x e ↔ Entry y z s x e := by
  unfold Paper.Witness Entry Parameters Accepts
  simp only [Paper.admissible_iff]
  exact Iff.rfl

def Cover : Prop :=
  ∀ y z s x e, 29*R/16 ≤ y → y < 117*R/32 → z < 8*R →
  s<D₀ → x<D₀ → e<D₀ → 2 ∣ s → Nat.Coprime s 15 → Entry y z s x e

-- lem:cover
theorem cover : Complete.manuscript_cover ↔ Cover := by
  change Paper.FiniteCover ↔ Cover
  unfold Paper.FiniteCover Cover
  simp only [entry_iff]
  exact Iff.rfl

-- prop:large
theorem large (h : Cover) (n : ℕ) (bound : 2^80 ≤ n) : SevenPositive n :=
  Paper.large_from_cover (cover.mpr h) n bound

/- Check the specific parameter choices in Example 5.2. The coordinate
   lists below are the 16, 9 and 25 witnesses in verification/threshold.json.
   Test quantifies over all lifts, so it remains to relate each lift to its
   row by Euclidean division. -/
private def checkRow (D m : ℕ) (rows : List Triple) (i : ℕ) : Bool :=
  let u := rows[i]?.getD (0,0,0)
  decide (u.1<D ∧ u.2.1<D ∧ u.2.2<D ∧
    (3*u.1^2+3*u.2.1^2+4*u.2.2^2)%D=22782%m+m*i)

private theorem test_rows {D m : ℕ} (hm : 0<m) (hd : m ∣ D)
    (rows : List Triple) (h : (List.range (D/m)).all (checkRow D m rows) = true) :
    Test 1 (3,3,4) D m 22782 := by
  intro t ht e
  have hi : t/m < D/m := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rwa [Nat.div_mul_cancel hd]
  have v := List.all_eq_true.mp h (t/m) (List.mem_range.mpr hi)
  unfold checkRow at v
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true v
  refine ⟨_,_,_,a,b,c,?_⟩
  rw [one_mul, d, ← e, Nat.mod_add_div]

private theorem cutoff_local : Accepts ![3,3,4] 22782 := by
  refine ⟨1,(3,3,4),⟨by decide +kernel,one_dvd _,Equiv.refl _,fun _ => 1,?_⟩,?_,?_,?_⟩
  · intro i
    fin_cases i <;> decide
  · apply test_rows (by decide) (by decide)
      [(883,1,0),(13,1,0),(909,1,0),(243,1,0),(653,1,0),
       (499,1,0),(397,1,0),(755,1,0),(141,1,0),(1011,1,0),
       (115,1,0),(781,1,0),(371,1,0),(525,1,0),(627,1,0),
       (269,1,0)]
    decide +kernel
  · apply test_rows (by decide) (by decide)
      [(120,344,363),(120,182,363),(120,20,363),(120,142,363),(120,304,363),
       (120,263,363),(120,101,363),(120,61,363),(120,223,363)]
    decide +kernel
  · apply test_rows (by decide) (by decide)
      [(61,14,62),(61,34,62),(61,46,62),(61,24,62),(61,6,62),
       (61,11,62),(61,9,62),(61,54,62),(61,1,62),(61,31,62),
       (61,36,62),(61,16,62),(61,29,62),(61,26,62),(61,56,62),
       (61,61,62),(61,41,62),(61,4,62),(61,51,62),(61,44,62),
       (61,39,62),(61,59,62),(61,21,62),(61,49,62),(61,19,62)]
    decide +kernel

def CutoffParameters : Prop :=
  let n : ℕ := 2^80
  let S : ℕ := 2^26
  let s := S/R
  let x := 8*S
  let e := 189901784287455915
  let a := 121944898
  let y := 60972449
  let z := 207463006
  let J := 7*R
  let w := R/4
  (4*S^3 ≤ n ∧ n < 32*S^3 ∧ S=R*s ∧ s=2 ∧
    2*a^3 < 3*n ∧ 3*n ≤ 2*(a+1)^3 ∧ a+1 ≤ x ∧ x < a+1+8*S ∧
    P x = n+8*S*e ∧ y=a/s ∧ z=(x-a-1)/s ∧
    29*R/16 ≤ y ∧ y < 117*R/32 ∧ z < 8*R ∧
    s<D₀ ∧ x<D₀ ∧ e<D₀ ∧ 2 ∣ s ∧ Nat.Coprime s 15 ∧
    x=S+J*s ∧ w*s=2^24 ∧ 3940649673949182%B=22782) ∧
    Parameters y z s x e w J (R-1) 3 22782 ![3,3,4]

private theorem cutoff_parameters : CutoffParameters := by
  refine ⟨by decide +kernel,?_,?_,?_,⟨⟨0,rfl⟩,?_⟩,?_,cutoff_local,?_,?_,?_,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · intro i
    fin_cases i <;> decide +kernel
  · rintro _ ⟨i,rfl⟩
    fin_cases i <;> decide
  all_goals try simp only [Fin.sum_univ_succ]
  all_goals decide +kernel

-- ex:cutoff
theorem cutoff :
    CutoffParameters ∧
    2^80 = P (2^26) + 2*(P (3*2^24) + P (3*2^24) + P (4*2^24)) +
      4*2^24*3940649673949182 ∧
    3940649673949182 = 3*32034901^2 + 3*16950369^2 + 4*18^2 ∧
    2^80 = P 67108864 + P 18296747 + P 82366549 + P 33381279 +
      P 67282017 + P 67108846 + P 67108882 :=
  ⟨cutoff_parameters, Paper.cutoff_quotient.1, Paper.cutoff_quotient.2, at_threshold⟩

-- lem:sound
theorem direct {box : Direct.Rectangle} {x e s y z : ℕ}
    (pass : ∀ a : Direct.State, a.L < 5 → a.G < 2 → a.H < 5 → Direct.Tree box a 0 0 0 0)
    (contains : Direct.Contains box y z x)
    (even : s%2=0) (at3 : s%3 ≠ 0) (at5 : s%5 ≠ 0) : Entry y z s x e :=
  (entry_iff ..).mp (Paper.direct_witness pass contains even at3 at5)

-- lem:divisor
theorem divisor {τ : ℤ} (ht : τ = 0 ∨ τ = 1) {p : ℕ} (hp : p.Prime)
    (X : Rotation.V) (pos : 0 < Rotation.N τ X)
    (small : Rotation.N τ X < (p : ℤ)^2) (div : (p : ℤ) ∣ Rotation.N τ X) :
    ∃ w, Rotation.N τ w = p ∧
      ∃ v, Rotation.mul τ X (Rotation.star τ w) = Rotation.scale p v :=
  Rotation.divisor ht hp X pos small div

-- lem:arm
theorem arm {f : Triple} {q g K t j v W x e P₀ H ρ Y p₀ m : ℕ}
    (hK : K=q*g) (hm : 3*K ∣ 3^19) (hv : Nat.Coprime v (3^19))
    (inv : P₀*(v*W)^2 ≡ 1 [MOD 3^19]) (fixed : H*(v*W) ≡ x [MOD 3^19])
    (root : (P₀+6*H^2)*ρ+2*ρ^3 ≡ 6*H*ρ^2+24*P₀*e [MOD 3^19])
    (shift : j ≡ v*ρ+q*t [MOD 3*K]) (ht : t ≡ 2*Grid.tot f [MOD 3])
    (hp : P₀ ≡ p₀ [MOD g]) (hh : H ≡ ρ+Y [MOD g])
    (test : v*v*(t*p₀+6*t*Y*Y)+2*q*q*t*t*t ≡
      v*v*(2*Grid.tot f*p₀+12*m)+6*v*q*t*t*Y+4*q*q*Grid.cubes f [MOD 3*g]) :
    j*(6*x^2+1)+2*j^3*W^2 ≡ 24*v*e+6*x*j^2*W+4*Grid.cubes f*q^3*W^2+
      2*Grid.tot f*q+12*q*(m*(v*W)^2) [MOD 3*K] := by
  have h := Grid.undo_three hK hm hv inv fixed root shift ht hp hh test
  rw [hK, ← mul_assoc 3 q g]
  exact h

end Octahedral.PaperAlignment

#print axioms Octahedral.PaperAlignment.main
#print axioms Octahedral.PaperAlignment.extend
#print axioms Octahedral.PaperAlignment.small
#print axioms Octahedral.PaperAlignment.small_range
#print axioms Octahedral.PaperAlignment.jones_pall
#print axioms Octahedral.PaperAlignment.all_lifts
#print axioms Octahedral.PaperAlignment.unit_square
#print axioms Octahedral.PaperAlignment.regular
#print axioms Octahedral.PaperAlignment.compatible
#print axioms Octahedral.PaperAlignment.local_corollary
#print axioms Octahedral.PaperAlignment.mixed
#print axioms Octahedral.PaperAlignment.cover
#print axioms Octahedral.PaperAlignment.large
#print axioms Octahedral.PaperAlignment.cutoff
#print axioms Octahedral.PaperAlignment.direct
#print axioms Octahedral.PaperAlignment.divisor
#print axioms Octahedral.PaperAlignment.arm
