import GridJoin
import GridPaper

/-!
Sections 6–7. The direct traversal takes the conjunction over missing
digits *after* forming the union over substitutions. This differs
from the more restrictive per-substitution masks in GridEngine.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Octahedral.Direct

open Grid Transfer

def Tensor (e : Entry) (J K a b c : ℕ) : Prop :=
  ∃ s : Substitution, Matches e s ∧
    Lifts s.h s.g 4096 (2^J) a ∧ Lifts s.h s.g 2187 (3^K) b ∧ Lifts s.h s.g 125 5 c

def ReducedTensor (e : Entry) (J K i j x y z : ℕ) : Prop :=
  ∀ a b : ℕ, a < 2^J → b < 3^K → a ≡ x [MOD 2^i] → b ≡ y [MOD 3^j] →
    Tensor e J K a b z

theorem more_digits {h d m n a r : ℕ} {g : Triple} (hm : m ∣ n)
    (e : r ≡ a [MOD m]) (h0 : Lifts h g d m a) : Lifts h g d n r :=
  fun t ht eq => h0 t ht (((show t ≡ r [MOD n] from eq).of_dvd hm).trans e)

private theorem unscale {S d m h a r P : ℕ} {g : Triple}
    (hd : 0<d) (hm : m ∣ d) (cp : Nat.Coprime S d)
    (inv : P*S^2 ≡ 1 [MOD m]) (e : a ≡ r*P [MOD m])
    (h0 : Lifts h g d m a) : Lifts h g d m r := by
  have back : a*S^2 ≡ r [MOD m] := by
    apply (e.mul_right _).trans
    rw [mul_assoc]
    simpa only [mul_one] using inv.mul_left r
  apply more_digits (dvd_refl _) back.symm
  rw [scaled_iff hd hm] at h0 ⊢
  exact (Profiles.square_unit hm cp).mpr h0

theorem common_choice {e : Entry} {J K i j x y z M S P : ℕ}
    (hJ : J≤8) (hK : K≤5) (hi : i≤J) (hj : j≤K)
    (ok : ReducedTensor e J K i j x y z)
    (cp3 : Nat.Coprime S 3) (cp5 : Nat.Coprime S 5)
    (inv3 : P*S^2 ≡ 1 [MOD 243]) (inv5 : P*S^2 ≡ 1 [MOD 5])
    (u : M ≡ x [MOD 2^i]) (v : M ≡ y*S^2 [MOD 3^j]) (w : M ≡ z*S^2 [MOD 5]) :
    Grid.Local e M := by
  have dk : 3^K ∣ 243 := Nat.pow_dvd_pow 3 hK
  have dj : 3^j ∣ 3^K := Nat.pow_dvd_pow 3 hj
  have v' : M*P ≡ y [MOD 3^j] := by
    apply (v.mul_right P).trans
    rw [mul_assoc,mul_comm (S^2)]
    simpa only [mul_one] using (inv3.of_dvd (dvd_trans dj dk)).mul_left y
  have w' : M*P ≡ z [MOD 5] := by
    apply (w.mul_right P).trans
    rw [mul_assoc,mul_comm (S^2)]
    simpa only [mul_one] using inv5.mul_left z
  have e2 := Nat.mod_modEq M (2^J)
  have e3 := Nat.mod_modEq (M*P) (3^K)
  obtain ⟨s,hs,t2,t3,t5⟩ := ok (M%2^J) (M*P%3^K)
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))
    ((e2.of_dvd (Nat.pow_dvd_pow _ hi)).trans u) ((e3.of_dvd dj).trans v')
  exact ⟨s,hs,more_digits (Nat.pow_dvd_pow 2 hJ) e2.symm t2,
    unscale (by decide) (by decide) (cp3.pow_right 7) inv3 (Nat.ModEq.refl (M*P))
      (more_digits dk e3.symm t3),
    unscale (by decide) (by decide) (cp5.pow_right 3) inv5 w'.symm t5⟩

end Octahedral.Direct
