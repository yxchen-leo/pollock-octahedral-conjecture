import SplitTransfer

/-!
Local restrictions for the three small forms. If the value vanishes
modulo an anisotropic odd prime, each coefficient times its coordinate
vanishes as well. The value modulo p² then depends only on coordinates
modulo p. This permits a small kernel check at both odd primes.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

open Transfer

def base (D : ℕ) : Triple :=
  if D = 3 then (1,1,3) else if D = 10 then (1,2,5) else (1,3,10)

def Domain (D : ℕ) := D = 3 ∨ D = 10 ∨ D = 30

def oddOK (D n : ℕ) : Prop :=
  (D = 10 ∨ n%3 ≠ 0 ∨ n%9 = 3) ∧
  (D = 3 ∨ n%5 ≠ 0 ∨ (D = 10 ∧ (n%25 = 5 ∨ n%25 = 20)) ∨
    (D = 30 ∧ (n%25 = 10 ∨ n%25 = 15)))

def allowed (D n : ℕ) : Prop :=
  n%4 ≠ 0 ∧ oddOK D n ∧ (D = 30 → n%16 ≠ 2)

def check_odd (f : Triple) (p : ℕ) (take : ℕ → Bool) : Bool :=
  grid p fun x y z =>
    let n := val f x y z
    decide (n%p ≠ 0) ||
      (decide (p ∣ f.1*x ∧ p ∣ f.2.1*y ∧ p ∣ f.2.2*z) &&
       (if n%(p^2) == 0 then decide (x=0 ∧ y=0 ∧ z=0) else take (n%(p^2))))

theorem digit {a p x : ℕ} (hd : p ∣ a*(x%p)) :
    a*(x%p)^2 ≡ a*x^2 [MOD p^2] := by
  obtain ⟨w,hw⟩ := hd
  have aux (r k : ℕ) (h : a*r = p*w) : a*r^2 ≡ a*(r+p*k)^2 [MOD p^2] := by
    rw [show a*(r+p*k)^2 = a*r^2+p^2*(2*w*k+a*k^2) by
      linear_combination 2*p*k*h]
    simp [Nat.ModEq,Nat.add_mul_mod_self_left]
  simpa only [Nat.mod_add_div] using aux (x%p) (x/p) hw

theorem check_odd_sound {f : Triple} {p : ℕ} {take : ℕ → Bool} (hp : 0 < p)
    (ok : check_odd f p take) (x y z : ℕ) (h : val f x y z % p = 0) :
    (val f x y z % p^2 = 0 → p ∣ x ∧ p ∣ y ∧ p ∣ z) ∧
    (val f x y z % p^2 ≠ 0 → take (val f x y z % p^2)) := by
  have hi := grid_at ok hp x y z
  have hv : val f (x%p) (y%p) (z%p) % p = 0 :=
    Eq.trans (valPeriod f x y z (dvd_pow_self _ (by decide)) (dvd_mul_left _ _)) h
  simp only [hv,ne_eq,not_true_eq_false,decide_false,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨⟨hx,hy,hz⟩,hi⟩ := hi
  have e : val f (x%p) (y%p) (z%p) % p^2 = val f x y z % p^2 :=
    ((digit hx).add (digit hy)).add (digit hz)
  rw [e] at hi
  split at hi
  · rename_i h0
    simp only [beq_iff_eq] at h0
    simp only [decide_eq_true_eq] at hi
    exact ⟨fun _ => ⟨Nat.dvd_of_mod_eq_zero hi.1,Nat.dvd_of_mod_eq_zero hi.2.1,
      Nat.dvd_of_mod_eq_zero hi.2.2⟩,fun h' => (h' h0).elim⟩
  · rename_i h0
    simp only [beq_iff_eq] at h0
    exact ⟨fun h' => (h0 h').elim,fun _ => hi⟩

def guard3 (n : ℕ) := decide (n = 3)
def guard5 (D n : ℕ) :=
  decide ((D = 10 ∧ (n = 5 ∨ n = 20)) ∨ (D = 30 ∧ (n = 10 ∨ n = 15)))

theorem at3 {D : ℕ} (h : Domain D) (hD : D ≠ 10) :
    check_odd (base D) 3 guard3 = true := by
  rcases h with rfl|rfl|rfl
  · decide +kernel
  · contradiction
  · decide +kernel

theorem at5 {D : ℕ} (h : Domain D) (hD : D ≠ 3) :
    check_odd (base D) 5 (guard5 D) = true := by
  rcases h with rfl|rfl|rfl
  · contradiction
  · decide +kernel
  · decide +kernel

theorem at2 (x y z : ℕ) :
    val (base 30) x y z % 16 ≠ 2 ∧
    (val (base 30) x y z % 8 = 0 → 2 ∣ x ∧ 2 ∣ y ∧ 2 ∣ z) := by
  have h : grid 8 (fun a b c => decide
    (val (base 30) a b c % 16 ≠ 2 ∧
     (val (base 30) a b c % 8 = 0 → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c))) := by decide +kernel
  have hr := of_decide_eq_true (grid_at h (by decide) x y z)
  have e := valPeriod (base 30) x y z (m:=16) (p:=8) (by decide) (by decide)
  have e' := e.of_dvd (show 8 ∣ 16 by decide)
  unfold Nat.ModEq at e e'
  rw [e,e'] at hr
  omega

end Octahedral.Mordell
