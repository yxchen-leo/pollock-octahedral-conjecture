import GramMoves

/-!
Choose a minimum-trace representative. Sorting the diagonal, changing signs
and comparing five short shears give explicit reduction inequalities.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Octahedral.Mordell

structure Reduced (P : Gram) : Prop where
  pos : 0 < P.a
  ab : P.a ≤ P.b
  bc : P.b ≤ P.c
  fn : 0 ≤ P.f
  gn : 0 ≤ P.g
  fb : 2*P.f ≤ P.b
  ga : 2*P.g ≤ P.a
  ha : 2*P.h ≤ P.a
  ah : -P.a ≤ 2*P.h
  sum : 2*(P.f+P.g-P.h) ≤ P.a+P.b

theorem arrange (P : Gram) :
    ∃ Q, Goes P Q ∧ trace Q = trace P ∧ Q.a ≤ Q.b ∧ Q.b ≤ Q.c := by
  have h : (P.a ≤ P.b ∧ P.b ≤ P.c) ∨ (P.b ≤ P.a ∧ P.a ≤ P.c) ∨
      (P.b ≤ P.c ∧ P.c ≤ P.a) ∨ (P.c ≤ P.a ∧ P.a ≤ P.b) ∨
      (P.c ≤ P.b ∧ P.b ≤ P.a) ∨ (P.a ≤ P.c ∧ P.c ≤ P.b) := by omega
  rcases h with h|h|h|h|h|h
  · exact ⟨P,Goes.refl _,rfl,h⟩
  · exact ⟨_,goes_swap P,by simp only [trace,swap]; ring,h⟩
  · exact ⟨_,goes_cycle P,by simp only [trace,cycle]; ring,h⟩
  · exact ⟨_,(goes_cycle P).trans (goes_cycle _),by simp only [trace,cycle]; ring,h⟩
  · exact ⟨_,(goes_cycle P).trans (goes_swap _),by simp only [trace,cycle,swap]; ring,h⟩
  · exact ⟨_,(goes_swap P).trans (goes_cycle _),by simp only [trace,swap,cycle]; ring,h⟩

theorem standardize (P : Gram) :
    ∃ Q, Goes P Q ∧ trace Q = trace P ∧ Q.a ≤ Q.b ∧ Q.b ≤ Q.c ∧ 0 ≤ Q.f ∧ 0 ≤ Q.g := by
  obtain ⟨Q,hq,he,ha,hb⟩ := arrange P
  have sign (a : ℤ) : ∃ i : ℤ, (i = 1 ∨ i = -1) ∧ 0 ≤ i*a := by
    by_cases h : 0 ≤ a
    · exact ⟨1,Or.inl rfl,by omega⟩
    exact ⟨-1,Or.inr rfl,by omega⟩
  obtain ⟨i,hi,hi'⟩ := sign Q.g
  obtain ⟨j,hj,hj'⟩ := sign Q.f
  exact ⟨_,hq.trans (goes_signs Q i j hi hj),he,ha,hb,hj',hi'⟩

theorem minimum {P : Gram} (hp : Pos P) :
    ∃ Q, Goes P Q ∧ ∀ R, Goes P R → trace Q ≤ trace R := by
  classical
  let s (n : ℕ) : Prop := ∃ Q, Goes P Q ∧ (trace Q).toNat = n
  have e : ∃ n, s n := ⟨_,P,Goes.refl _,rfl⟩
  obtain ⟨Q,hq,he⟩ := Nat.find_spec e
  refine ⟨Q,hq,?_⟩
  intro R hr
  have ht := Nat.find_min' e (show s (trace R).toNat from ⟨R,hr,rfl⟩)
  obtain ⟨ha,hb,hc⟩ := diag_pos (hr.pos hp)
  unfold trace at *
  omega

theorem reduction {P : Gram} (hp : Pos P) : ∃ Q, Goes P Q ∧ Reduced Q := by
  obtain ⟨R,hr,hmin⟩ := minimum hp
  obtain ⟨Q,hq,he,ha,hb,hf,hg⟩ := standardize R
  have h := hr.trans hq
  have low (i j k : ℤ) : trace Q ≤ trace (shift Q i j k) := by
    rw [he]
    exact hmin _ (h.trans (goes_shift _ _ _ _))
  refine ⟨Q,h, (diag_pos (h.pos hp)).1,ha,hb,hf,hg,?_,?_,?_,?_,?_⟩
  · have := low 0 0 (-1)
    simp only [trace,shift] at this
    linarith
  · have := low 0 (-1) 0
    simp only [trace,shift] at this
    linarith
  · have := low (-1) 0 0
    simp only [trace,shift] at this
    linarith
  · have := low 1 0 0
    simp only [trace,shift] at this
    linarith
  · have := low 0 (-1) (-1)
    simp only [trace,shift] at this
    linarith

end Octahedral.Mordell
