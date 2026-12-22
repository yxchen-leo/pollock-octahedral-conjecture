import GramBound
import GramMarkers

/-!
The reduction inequalities give a ≤ 4, b ≤ 10. Once a,b,f,g,h
are known, c is forced by the determinant since ab−h² is positive.
All tests in this classification are evaluated by the kernel.
-/
set_option autoImplicit false
set_option maxHeartbeats 15000000
namespace Octahedral.Mordell

set_option maxRecDepth 10000

def model (D : ℤ) : Gram :=
  if D = 3 then ⟨1,1,3,0,0,0⟩ else
  if D = 10 then ⟨1,2,5,0,0,0⟩ else ⟨1,3,10,0,0,0⟩

def make (D a b f g h : ℤ) : Gram :=
  ⟨a,b,(D + a*f^2 + b*g^2 - 2*f*g*h)/(a*b-h^2),f,g,h⟩

theorem make_eq {P : Gram} (hr : Reduced P) :
    make (det P) P.a P.b P.f P.g P.h = P := by
  have h : P.a*P.b-P.h^2 ≠ 0 := by
    have hb := hr.ab
    have ha := hr.pos
    nlinarith [mul_nonneg (sub_nonneg.mpr hr.ha) (sub_nonneg.mpr hr.ah)]
  have e : det P + P.a*P.f^2 + P.b*P.g^2 - 2*P.f*P.g*P.h =
      (P.a*P.b-P.h^2)*P.c := by unfold det; ring
  unfold make
  rw [e,Int.mul_ediv_cancel_left _ h]

def check_one (D : ℤ) (P : Gram) : Bool :=
  !(decide (P.b ≤ P.c ∧ 2*(P.f+P.g-P.h) ≤ P.a+P.b ∧ det P = D)) ||
  !(passes D P) ||
  decide (P.a = (model D).a ∧ P.b = (model D).b ∧ P.c = (model D).c ∧
    P.f = 0 ∧ P.g = 0 ∧ P.h = 0)

def through (k : ℤ) (test : ℤ → Bool) :=
  (List.range (k.toNat+1)).all (fun t => test t)

theorem through_at {k : ℤ} {test : ℤ → Bool} (ok : through k test = true)
    {t : ℤ} (h : 0 ≤ t) (ht : t ≤ k) : test t = true := by
  have ha := List.all_eq_true.mp ok t.toNat (List.mem_range.mpr (by omega))
  rwa [Int.toNat_of_nonneg h] at ha

def check_small (D : ℤ) : Bool :=
  through 4 fun a => (a == 0) ||
  through 10 fun b => decide (b < a ∨ 4*D < a*b*b) ||
  through (b/2) fun f =>
  through (a/2) fun g =>
  through (2*(a/2)) fun i => check_one D (make D a b f g (i-a/2))

theorem check_three : check_small 3 = true := by decide +kernel
theorem check_ten : check_small 10 = true := by decide +kernel
theorem check_thirty : check_small 30 = true := by decide +kernel

def Disc (D : ℤ) : Prop := D = 3 ∨ D = 10 ∨ D = 30

theorem classified {P : Gram} {D : ℤ} (hD : Disc D) (hr : Reduced P)
    (hd : det P = D) (hm : Mark D P) : P = model D := by
  have ok : check_small D = true := by
    rcases hD with rfl|rfl|rfl
    · exact check_three
    · exact check_ten
    · exact check_thirty
  have hd30 : D ≤ 30 := by unfold Disc at hD; omega
  obtain ⟨ha,hb,_,_⟩ := small_bounds hr (by omega)
  have hp := hr.pos
  have hab := hr.ab
  have hbc := hr.bc
  have hbb : P.a*P.b*P.b ≤ 4*D := by
    have h1 : 0 ≤ P.a*P.b := mul_nonneg (by omega) (by omega)
    rw [← hd]
    exact (mul_le_mul_of_nonneg_left hbc h1).trans (determinant_bound hr)
  have ha' := through_at ok (by omega) ha
  simp only [beq_iff_eq,Bool.or_eq_true] at ha'
  have hb' := through_at (ha'.resolve_left (by omega)) (by omega) hb
  simp only [decide_eq_true_eq,Bool.or_eq_true] at hb'
  have hf := through_at (hb'.resolve_left (by omega)) hr.fn (by have := hr.fb; omega)
  have hg := through_at hf hr.gn (by have := hr.ga; omega)
  have hh := through_at hg (t:=P.h+P.a/2)
    (by have := hr.ah; omega) (by have := hr.ha; omega)
  rw [add_sub_cancel_right,← hd,make_eq hr,hd] at hh
  have hv : P.b ≤ P.c ∧ 2*(P.f+P.g-P.h) ≤ P.a+P.b ∧ det P = D :=
    ⟨hr.bc,hr.sum,hd⟩
  simp only [check_one,decide_eq_true hv,passes_of hm,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] at hh
  obtain ⟨a,b,c,f,g,h⟩ := hh
  refine Gram.ext a b c (f.trans ?_) (g.trans ?_) (h.trans ?_)
  all_goals unfold model; split_ifs <;> rfl

theorem represent {P : Gram} {D : ℤ} (hD : Disc D)
    (hp : Pos P) (hd : det P = D) (hm : Mark D P) (u : Point) :
    ∃ v, value P u = value (model D) v := by
  obtain ⟨Q,hq,hr⟩ := reduction hp
  have he := classified hD hr (hq.disc.trans hd) (mark_goes hq hm)
  obtain ⟨T,hT⟩ := hq.transport
  exact ⟨T u,by rw [← he]; exact (hT u u).symm⟩

end Octahedral.Mordell
