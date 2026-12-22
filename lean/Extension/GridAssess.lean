import GridPacked
import GridFrame
import GridJoin

/-! Meaning of an individual bit of a checked slice of jobs. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


theorem state5_lt {S X E e x s : ℕ} (st : Fifth S X E e x s) : state5 e x s < 50 := by
  change (e*5+x)*2+(s-1) < 50
  have := st.he
  have := st.hx
  have := st.h2
  omega

theorem requested_lt (t : ℕ) : requested t < 2^50 := pick_lt t 70 50

theorem included_bit {a b n : ℕ} (eq : Nat.beq (Nat.land a b) b)
    (hit : b.testBit n) : a.testBit n = true := by
  have h := eq_test eq
  exact (hit_and (show (Nat.land a b).testBit n = true by rw [h]; exact hit)).1

def CoversJob (t y z X n : ℕ) :=
  Inside t y z ∧ CompatibleA t X ∧ (requested t).testBit n = true

theorem checked_sound {q : Slice} {t y z S X E e x s : ℕ}
    (even : S%2=0) (h3 : S%3≠0) (st : Fifth S X E e x s)
    (ok : Checked q) (mem : t ∈ jobs q) (cov : CoversJob t y z X (state5 e x s)) :
    PaperPoint y z S X E := by
  obtain ⟨data,yes⟩ := ok
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨inside,der,need⟩ := cov
  have lt := (state5_lt st).trans (by decide : 50<96)
  have w : Fits requested := fun j => (requested_lt j).trans (by decide)
  have bit : (roll (jobs q) requested).testBit (96*i+state5 e x s) :=
    (roll_bit w pos lt).trans need
  unfold assess at yes
  have h := included_bit yes bit
  obtain ⟨wd,cap,K,r,Y,p,m,arm,test,hit⟩ := verdict_sound (X:=X) (E:=E) h3 h
  obtain ⟨a,g,b,f⟩ := allowed_sound inside der pos lt hit
  exact finish_word even h3 st a g b f arm test

theorem in_checked {l : List Slice} {q : Slice} (ok : AllChecked l)
    (m : q ∈ l) : Checked q := by
  induction ok with
  | nil => simp at m
  | cons a _ ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact a
    · exact ih h

theorem all_checked_sound {l : List Slice} {y z S X E e x s : ℕ}
    (even : S%2=0) (h3 : S%3≠0) (st : Fifth S X E e x s) (ok : AllChecked l)
    (cov : ∃ t ∈ l.flatMap jobs, CoversJob t y z X (state5 e x s)) :
    PaperPoint y z S X E := by
  obtain ⟨t,mem,c⟩ := cov
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp mem
  exact checked_sound even h3 st (in_checked ok hq) h c

end Octahedral.Grid
