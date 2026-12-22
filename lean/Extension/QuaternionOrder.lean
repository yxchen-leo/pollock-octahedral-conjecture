import SplitTransfer

/-!
The two definite quaternion orders used for the descent. With j² = t j − 1,
the four coordinates stand for (a + b j) + (c + d j) i, where i² = −1
and i j = (t − j) i. The values t = 0 and t = 1 give two Gaussian or
two Eisenstein pairs. All identities here are integral polynomial identities.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Octahedral.Rotation

@[ext] structure V where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def real (s : ℤ) : V := ⟨s,0,0,0⟩
def sub (x y : V) : V := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
def scale (m : ℤ) (x : V) : V := ⟨m*x.a,m*x.b,m*x.c,m*x.d⟩

def N (t : ℤ) (x : V) : ℤ :=
  x.a^2 + t*x.a*x.b + x.b^2 + (x.c^2 + t*x.c*x.d + x.d^2)

def star (t : ℤ) (x : V) : V := ⟨x.a+t*x.b, -x.b,-x.c,-x.d⟩

def mul (t : ℤ) (x y : V) : V :=
  ⟨x.a*y.a-x.b*y.b-x.c*(y.c+t*y.d)-x.d*y.d,
   x.a*y.b+x.b*y.a+t*x.b*y.b-x.d*y.c+x.c*y.d,
   x.a*y.c-x.b*y.d+x.c*(y.a+t*y.b)+x.d*y.b,
   x.a*y.d+x.b*y.c+t*x.b*y.d+x.d*y.a-x.c*y.b⟩

theorem norm_scale (t m : ℤ) (x : V) :
    N t (scale m x) = m^2 * N t x := by simp only [N,scale]; ring

theorem norm_star (t : ℤ) (x : V) : N t (star t x) = N t x := by
  simp only [N,star]
  ring

theorem norm_mul (t : ℤ) (x y : V) :
    N t (mul t x y) = N t x * N t y := by simp only [N,mul]; ring

theorem mul_assoc (t : ℤ) (x y z : V) :
    mul t (mul t x y) z = mul t x (mul t y z) := by
  ext <;> simp only [mul] <;> ring

theorem mul_star (t : ℤ) (x : V) :
    mul t x (star t x) = real (N t x) := by
  ext <;> simp only [mul,star,real,N] <;> ring

theorem star_mul (t : ℤ) (x y : V) :
    star t (mul t x y) = mul t (star t y) (star t x) := by
  ext <;> simp only [mul,star] <;> ring

theorem scale_mul (t m : ℤ) (x y : V) :
    mul t (scale m x) y = scale m (mul t x y) := by
  ext <;> simp only [mul,scale] <;> ring

theorem scale_mul_right (t m : ℤ) (x y : V) :
    mul t x (scale m y) = scale m (mul t x y) := by
  ext <;> simp only [mul,scale] <;> ring

theorem desc_identity {t m p : ℤ} {q : V} (l : V) (h : N t q = m*p) :
    mul t (sub (star t q) (scale m l)) q = scale m (sub (real p) (mul t l q)) := by
  ext <;> simp only [mul,sub,star,scale,real]
  · unfold N at h
    linear_combination h
  all_goals ring

def Right (t : ℤ) (X : V) (p : ℤ) (q : V) : Prop :=
  ∃ u, mul t X (star t q) = scale p u

theorem right_left {t p : ℤ} {X q : V} (r : Right t X p q) (l : V) :
    Right t X p (mul t l q) := by
  obtain ⟨u,hu⟩ := r
  exact ⟨mul t u (star t l), by rw [star_mul,← mul_assoc,hu,scale_mul]⟩

theorem right_step {t p : ℤ} {X q : V} (r : Right t X p q) (l : V) :
    Right t X p (sub (real p) (mul t l q)) := by
  obtain ⟨u,hu⟩ := right_left r l
  refine ⟨sub X u,?_⟩
  generalize mul t l q = w at *
  rw [show mul t X (star t (sub (real p) w)) =
    sub (scale p X) (mul t X (star t w)) by ext <;> simp only [mul,star,sub,real,scale] <;> ring]
  rw [hu]
  ext <;> simp only [sub,scale] <;> ring

end Octahedral.Rotation
