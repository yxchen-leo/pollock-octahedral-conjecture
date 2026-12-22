import SmallLocal

/-!
Removal of powers of 3² and 5² by forced divisibility, followed by
powers of 4. At determinant 30 the forced divisibility by 2 is used
only on multiples of 8. When n is 4 modulo 8 the quotient is odd.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

open Transfer

theorem take_odd {f : Triple} {n p : ℕ} {take : ℕ → Bool} (hp : 0 < p)
    (ok : check_odd f p take) (loc : Local f n) (h : n%p = 0) (h' : n%p^2 ≠ 0) :
    take (n%p^2) = true := by
  obtain ⟨x,y,z,e⟩ := loc (p^2) (by positivity)
  have e' : val f x y z % p = 0 := Eq.trans (e.of_dvd (dvd_pow_self _ (by decide))) h
  have he : val f x y z % p^2 = n % p^2 := e
  have r := (check_odd_sound hp ok x y z e').2
  rw [he] at r
  exact r h'

theorem get_odd {D n : ℕ} (d : Domain D) (h : Local (base D) n)
    (h3 : D ≠ 10 → n%9 ≠ 0) (h5 : D ≠ 3 → n%25 ≠ 0) : oddOK D n := by
  constructor
  · by_cases h' : D = 10
    · exact Or.inl h'
    by_cases hn : n%3 = 0
    · exact .inr (.inr (of_decide_eq_true (take_odd (by decide) (at3 d h') h hn (h3 h'))))
    exact .inr (.inl hn)
  · by_cases h' : D = 3
    · exact Or.inl h'
    by_cases hn : n%5 = 0
    · exact .inr (.inr (of_decide_eq_true (take_odd (by decide) (at5 d h') h hn (h5 h'))))
    exact .inr (.inl hn)

theorem scale_val (f : Triple) (p x y z : ℕ) :
    val f (p*x) (p*y) (p*z) = p^2 * val f x y z := by unfold val; ring

theorem scale_result {f : Triple} {n : ℕ} (p : ℕ) (h : Represented f n) :
    Represented f (p^2*n) := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact ⟨p*x,p*y,p*z,(scale_val _ _ _ _ _).symm⟩

theorem divide_local {f : Triple} {n p k : ℕ} (hp : 0 < p) (hk : 0 < k)
    (h : Local f (p^2*n)) (hn : p^2*n % k = 0)
    (force : ∀ x y z, val f x y z % k = 0 → p ∣ x ∧ p ∣ y ∧ p ∣ z) :
    Local f n := by
  intro m hm
  obtain ⟨x,y,z,e⟩ := h (k*(p^2*m)) (by positivity)
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩ := force x y z (Eq.trans (e.of_dvd (dvd_mul_right _ _)) hn)
  have h1 : val f (p*u) (p*v) (p*w) ≡ p^2*n [MOD p^2*m] := e.of_dvd (dvd_mul_left _ _)
  rw [scale_val] at h1
  exact ⟨u,v,w,Nat.ModEq.mul_left_cancel' (by positivity) h1⟩

theorem divide_odd {f : Triple} {n p : ℕ} {take : ℕ → Bool} (hp : 0 < p)
    (ok : check_odd f p take) (h : Local f (p^2*n)) : Local f n := by
  apply divide_local hp (k:=p^2) (by positivity) h (Nat.mul_mod_right _ _)
  intro x y z he
  have hd : val f x y z % p = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_pow_self _ (by decide)) (Nat.dvd_of_mod_eq_zero he))
  exact (check_odd_sound hp ok _ _ _ hd).1 he

theorem odd_div4 {D n : ℕ} (h : oddOK D (4*n)) : oddOK D n := by
  unfold oddOK at *
  omega

def PrimitiveResult (D : ℕ) : Prop := ∀ n, allowed D n → Represented (base D) n

theorem strip_four {D : ℕ} (sol : PrimitiveResult D)
    (n : ℕ) (hn : 0 < n) (h : oddOK D n)
    (h30 : D = 30 → n%2 = 0 → Local (base D) n) : Represented (base D) n := by
  by_cases h4 : n%4 = 0
  · obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h4
    refine scale_result 2 (strip_four sol k (by omega) (odd_div4 h) ?_)
    intro hd hk
    subst D
    exact divide_local (p:=2) (k:=8) (by decide) (by decide) (h30 rfl (by omega))
      (by norm_num; omega) (fun x y z => (at2 x y z).2)
  refine sol n ⟨h4,h,?_⟩
  intro hd he
  subst D
  obtain ⟨x,y,z,e⟩ := h30 rfl (by omega) 16 (by decide)
  exact (at2 x y z).1 (Eq.trans e he)
termination_by n
decreasing_by omega

theorem strip_odd {D : ℕ} (d : Domain D) (sol : PrimitiveResult D)
    (n : ℕ) (h : Local (base D) n) : Represented (base D) n := by
  by_cases hz : n = 0
  · exact ⟨0,0,0,by simp [val,hz]⟩
  by_cases h3 : D ≠ 10 ∧ n%9 = 0
  · obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h3.2
    exact scale_result 3 (strip_odd d sol k (divide_odd (by decide) (at3 d h3.1) h))
  by_cases h5 : D ≠ 3 ∧ n%25 = 0
  · obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero h5.2
    exact scale_result 5 (strip_odd d sol k (divide_odd (by decide) (at5 d h5.1) h))
  exact strip_four sol n (by omega) (get_odd d h (fun a b => h3 ⟨a,b⟩)
    (fun a b => h5 ⟨a,b⟩)) (fun _ _ => h)
termination_by n
decreasing_by all_goals omega

theorem regular_of_primitive {D : ℕ} (d : Domain D) (sol : PrimitiveResult D) :
    Regular (base D) := fun n h => strip_odd d sol n h

end Octahedral.Mordell
