import FormsEight

/-!
Two regularity deductions from x² + y² + 3z². We use an elementary
change of variables on x² + 3y² away from the class 1 modulo 24.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Octahedral.Split
open Transfer Binary Rotation

theorem make_even {x y : ℤ} (hx : x%2 = 1) (hy : y%2 = 1) :
    ∃ a b : ℤ, x^2+3*y^2 = 4*a^2+12*b^2 ∧ (x%3 = 0 → a%3 = 0) := by
  obtain ⟨v,hv,h4⟩ : ∃ v : ℤ, v^2 = y^2 ∧ (x-v)%4 = 0 := by
    by_cases h : (x-y)%4 = 0
    · exact ⟨y,rfl,h⟩
    exact ⟨-y,by ring,by omega⟩
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr h4
  refine ⟨v+b,b,?_,by omega⟩
  rw [← hv,show x = 4*b+v by omega]
  ring

theorem make_odd {x y : ℤ} (hx : x%2 = 0) (hy : y%2 = 0)
    (h : (x^2+3*y^2)%8 = 4) :
    ∃ a b : ℤ, x^2+3*y^2 = a^2+3*b^2 ∧ b%2 = 1 := by
  have := sq8 x
  have := sq8 y
  obtain ⟨b,hb⟩ : ∃ b : ℤ, x-y = 2*b := ⟨(x-y)/2,by omega⟩
  refine ⟨2*y+b,b,?_,by omega⟩
  rw [show x = 2*b+y by omega]
  ring

theorem finish336 {n : ℕ} {x y z : ℤ} (e : (n:ℤ) = form 3 x y z)
    (hz : z%6 = 0) : Represented (1,3,36) n := by
  obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr hz
  refine signed y x w ?_
  rw [e,hw]
  unfold form
  norm_num
  ring

theorem odd336 {n : ℕ} {x y z : ℤ} (e : (n:ℤ) = form 3 x y z)
    (hz : z%3 = 0) (hz' : z%2 = 1) (hx : x%2 = 1) : Represented (1,3,36) n := by
  obtain ⟨a,b,h,h'⟩ := make_even hz' hx
  apply finish336 (x:=2*b) (y:=y) (z:=2*a)
  · unfold form at *
    linear_combination e + h
  · have := h' hz
    omega

theorem reduce336 {n : ℕ} (h4 : n%4 ≠ 2) (hs : ¬IsSquare n) {x y z : ℤ}
    (e : (n:ℤ) = form 3 x y z) (hz : z%3 = 0) : Represented (1,3,36) n := by
  by_cases hz' : z%2 = 0
  · exact finish336 e (by omega)
  by_cases hx : x%2 = 1
  · exact odd336 e hz (by omega) hx
  have hy : y%2 = 0 := by
    have := sq4 x
    have := sq4 y
    have := sq4 z
    unfold form at e
    omega
  by_cases hy3 : y%3 = 0
  · apply finish336 (x:=x) (y:=z) (z:=y) _ (by omega)
    rw [e]
    unfold form
    ring
  by_cases h : (y^2+3*x^2)%8 = 4
  · obtain ⟨a,b,he,hb⟩ := make_odd hy (by omega) h
    apply odd336 (x:=b) (y:=a) (z:=z) _ hz (by omega) hb
    unfold form at *
    linear_combination e + he
  have hn : n%24 = 1 := by
    have := sq3 y
    have := sq3 z
    have := sq8 x
    have := sq8 y
    have := sq8 z
    unfold form at e
    omega
  have e' : (n:ℤ) = form 3 x z y := by rw [e]; unfold form; ring
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate24 hn hs e'
  exact finish336 (e'.trans hr.1) (flip_three hq hz hy hr)

theorem restrictions336 {n : ℕ} (loc : Local (1,3,36) n) :
    n%3 ≠ 2 ∧ n%4 ≠ 2 := by
  constructor
  · obtain ⟨x,y,z,e⟩ := loc 3 (by decide)
    have h := Int.natCast_modEq_iff.mpr e
    unfold Int.ModEq at h
    push_cast at h
    have := sq3 x
    omega
  · obtain ⟨x,y,z,e⟩ := loc 4 (by decide)
    have h := Int.natCast_modEq_iff.mpr e
    unfold Int.ModEq at h
    push_cast at h
    have := sq4 x
    have := sq4 y
    have h1 : (x:ℤ)%2 = 0 ∨ (x:ℤ)%2 = 1 := by omega
    have h2 : (y:ℤ)%2 = 0 ∨ (y:ℤ)%2 = 1 := by omega
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> omega

theorem from113_1_3_36 (reg : Regular (1,1,3)) : Regular (1,3,36) := by
  intro n h
  by_cases hs : IsSquare n
  · exact square_first hs
  obtain ⟨h3,h4⟩ := restrictions336 h
  have loc : Local (1,1,3) n :=
    embedding (f:=(1,3,36)) ((1,0,0),(0,0,6),(0,1,0)) (by decide +kernel) h
  obtain ⟨y,z,x,e⟩ := toSigned (a:=1) (b:=1) (c:=3) (reg n loc)
  norm_num at e
  by_cases hz : z%3 = 0
  · exact reduce336 (x:=x) (y:=y) h4 hs (by rw [e]; unfold form; ring) hz
  · have := sq3 y
    have := sq3 z
    exact reduce336 (x:=x) (y:=z) (z:=y) h4 hs (by rw [e]; unfold form; ring) (by omega)


theorem from336_1_12_36 (reg : Regular (1,3,36)) : Regular (1,12,36) := by
  intro n h
  have loc : Local (1,3,36) n :=
    embedding (f:=(1,12,36)) ((1,0,0),(0,2,0),(0,0,1)) (by decide +kernel) h
  obtain ⟨x,y,z,e⟩ := toSigned (a:=1) (b:=3) (c:=36) (reg n loc)
  norm_num at e
  by_cases hy : y%2 = 0
  · obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr hy
    refine signed x v z ?_
    rw [e,hv]
    norm_num
    ring
  have hx : x%2 = 1 := by
    have h4 : n%4 = 0 ∨ n%4 = 1 := by
      obtain ⟨a,b,c,hc⟩ := h 4 (by decide)
      have ha := Int.natCast_modEq_iff.mpr hc
      unfold Int.ModEq at ha
      push_cast at ha
      have := sq4 a
      omega
    have := sq4 x
    have := sq4 y
    omega
  obtain ⟨a,b,he,_⟩ := make_even hx (by omega : y%2 = 1)
  refine signed (2*a) b z ?_
  rw [e,he]
  norm_num
  ring

theorem from336_1_48_144 (reg : Regular (1,3,36)) : Regular (1,48,144) := by
  intro n h
  have r := from336_1_12_36 reg
  by_cases hn : n%2 = 0
  · apply descend (f:=(1,12,36))
      ⟨4,2,2,2,1,((2,0,0),(0,1,0),(0,0,1)),[((1,0,0),(0,2,0),(0,0,2))]⟩
      (by decide +kernel) r h
    change Nat.testBit 1 (n%2) = true
    rw [hn]
    decide
  have loc : Local (1,12,36) n :=
    embedding (f:=(1,48,144)) ((1,0,0),(0,2,0),(0,0,2)) (by decide +kernel) h
  obtain ⟨x,y,z,e⟩ := toSigned (a:=1) (b:=12) (c:=36) (r n loc)
  norm_num at e
  have h8 : n%8 = 1 := by
    obtain ⟨a,b,c,hc⟩ := h 8 (by decide)
    have ha := Int.natCast_modEq_iff.mpr hc
    unfold Int.ModEq at ha
    push_cast at ha
    have := sq8 a
    omega
  have hp : y%2 = z%2 := by
    have := sq8 x
    have := sq4 y
    have := sq4 z
    omega
  by_cases hy : y%2 = 0
  · obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr hy
    obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr (hp.symm.trans hy)
    refine signed x u v ?_
    rw [e,hu,hv]
    norm_num
    ring
  obtain ⟨u,v,he,_⟩ := make_even (by omega : y%2 = 1) (by omega : z%2 = 1)
  refine signed x u v ?_
  norm_num
  linear_combination e + 12*he

end Octahedral.Split
