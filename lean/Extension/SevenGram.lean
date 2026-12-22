import GramClassify
import SmallMatrix

/-!
The unused forms involving seven can be obtained from (1,1,21).
Among the reduced forms of determinant 21, two minor tests at 3 and 7
identify the desired diagonal form. The reduction machinery is the
same as for the forms needed by the cover.
-/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
namespace Octahedral.Seven

open Transfer Mordell

def baseForm : Triple := (1,1,21)

def Marked (P : Gram) : Prop :=
  (∃ x y, minor P x y % 3 = 1) ∧
  (∃ x y, minor P x y % 7 = 1 ∨ minor P x y % 7 = 2 ∨ minor P x y % 7 = 4)

theorem carry {P Q : Gram} (h : Goes P Q) (m : Marked P) : Marked Q := by
  obtain ⟨T,hT⟩ := h.transport
  have e (u v : Point) : minor Q (T u) (T v) = minor P u v := by
    simp only [minor,value,hT]
  obtain ⟨⟨a,b,x⟩,c,d,y⟩ := m
  exact ⟨⟨T a,T b,by rw [e]; exact x⟩,T c,T d,by rw [e]; exact y⟩

def accepts (P : Gram) :=
  seen (adj P) 3 1 &&
  (seen (adj P) 7 1 || seen (adj P) 7 2 || seen (adj P) 7 4)

theorem accepts_of {P : Gram} (m : Marked P) : accepts P = true := by
  obtain ⟨⟨a,b,x⟩,c,d,y⟩ := m
  rw [minor_eq] at x y
  rw [accepts,Bool.and_eq_true]
  refine ⟨seen_of (by decide) x,?_⟩
  rcases y with y|y|y <;> simp [seen_of (by decide) y]

def uniqueTest (P : Gram) :=
  !(decide (P.b ≤ P.c ∧ 2*(P.f+P.g-P.h) ≤ P.a+P.b ∧ det P = 21)) ||
  !(accepts P) || decide (P.a=1 ∧ P.b=1 ∧ P.c=21 ∧ P.f=0 ∧ P.g=0 ∧ P.h=0)

def cases21 : Bool :=
  through 4 fun a => (a == 0) ||
  through 10 fun b => decide (b < a ∨ 4*21 < a*b*b) ||
  through (b/2) fun f =>
  through (a/2) fun g =>
  through (2*(a/2)) fun i => uniqueTest (make 21 a b f g (i-a/2))

private theorem computed : cases21 = true := by decide +kernel

theorem unique_reduced {P : Gram} (hr : Reduced P) (hd : det P = 21) (m : Marked P) :
    P = ⟨1,1,21,0,0,0⟩ := by
  obtain ⟨ha,hb,_,_⟩ := small_bounds hr (by omega)
  have hp := hr.pos
  have hab := hr.ab
  have hbc := hr.bc
  have hbb : P.a*P.b*P.b ≤ 4*21 := by
    have h1 : 0 ≤ P.a*P.b := mul_nonneg (by omega) (by omega)
    exact (mul_le_mul_of_nonneg_left hbc h1).trans ((determinant_bound hr).trans (by rw [hd]))
  have ok := computed
  unfold cases21 at ok
  have ha' := through_at ok (t:=P.a) (by omega) ha
  simp only [beq_iff_eq,Bool.or_eq_true] at ha'
  have hb' := through_at (ha'.resolve_left (by omega)) (by omega) hb
  simp only [decide_eq_true_eq,Bool.or_eq_true] at hb'
  have hf := through_at (hb'.resolve_left (by omega)) hr.fn (by have := hr.fb; omega)
  have hg := through_at hf hr.gn (by have := hr.ga; omega)
  have hh := through_at hg (t:=P.h+P.a/2)
    (by have := hr.ah; omega) (by have := hr.ha; omega)
  rw [add_sub_cancel_right,← hd,make_eq hr] at hh
  have hv : P.b ≤ P.c ∧ 2*(P.f+P.g-P.h) ≤ P.a+P.b ∧ det P = 21 :=
    ⟨hr.bc,hr.sum,hd⟩
  simp only [uniqueTest,decide_eq_true hv,accepts_of m,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at hh
  obtain ⟨a,b,c,f,g,h⟩ := hh
  exact Gram.ext a b c f g h

theorem to_diagonal {n : ℕ} {P : Gram} (hp : Pos P) (hd : det P = 21)
    (m : Marked P) (h : value P e₁ = n) : Represented baseForm n := by
  obtain ⟨Q,hq,hr⟩ := reduction hp
  have hQ := unique_reduced hr (hq.disc.trans hd) (carry hq m)
  obtain ⟨T,hT⟩ := hq.transport
  have e : value Q (T e₁) = n := (hT e₁ e₁).trans h
  rw [hQ] at e
  apply Binary.signed (a:=1) (b:=1) (c:=21) (T e₁).x (T e₁).y (T e₁).z
  rw [← e]
  norm_num [value,bi]
  ring

end Octahedral.Seven
