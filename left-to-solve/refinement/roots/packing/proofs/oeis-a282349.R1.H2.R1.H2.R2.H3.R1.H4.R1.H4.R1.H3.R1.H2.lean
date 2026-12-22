import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1

-- Step oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H2
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Classify covers of three digits with prescribed sum modulo three.

namespace PollockPattern

def Success (d : ℕ) (U V W : ℕ → Prop) : Prop :=
  ∀ i j k : ℕ, i<3 → j<3 → k<3 → (i+j+k)%3=d → U i ∨ V j ∨ W k

def Pattern (d : ℕ) (P Q S : ℕ → Prop) : Prop :=
  (∀ i : ℕ, i<3 → P i) ∨
  ∃ i j : ℕ, i<3 ∧ j<3 ∧ (∀ k : ℕ, k<3 → k≠i → P k) ∧
    (∀ k : ℕ, k<3 → k≠j → Q k) ∧ S ((6+d-i-j)%3)

theorem shift {d : ℕ} {U V W : ℕ → Prop} (h : Success d U V W) : Success d V W U := by
  intro i j k lt l' l'' e
  rcases h k i j l'' lt l' (by omega) with p|q|r
  · exact .inr (.inr p)
  · exact .inl q
  · exact .inr (.inl r)

theorem use_pattern {d : ℕ} {U V W : ℕ → Prop} (h : Pattern d U V W) :
    Success d U V W := by
  intro i j k hi hj hk e
  rcases h with all|⟨u,v,hu,hv,au,av,hit⟩
  · exact Or.inl (all i hi)
  by_cases p : i=u
  · by_cases q : j=v
    · exact Or.inr (Or.inr ((show (6+d-u-v)%3=k by omega) ▸ hit))
    exact Or.inr (Or.inl (av j hj q))
  exact Or.inl (au i hi p)

abbrev Others (P : ℕ → Prop) (u : ℕ) := ∀ i : ℕ, i<3 → i≠u → P i

/- Two different failed digits in each of two rows would realize every
possible digit sum, even with the third digit held fixed. -/
set_option maxHeartbeats 2000000 in
private theorem sums : ∀ d u v w i j : Fin 3, u≠i → v≠j →
    (u.val+v.val+w.val)%3=d.val ∨ (i.val+v.val+w.val)%3=d.val ∨
    (u.val+j.val+w.val)%3=d.val ∨ (i.val+j.val+w.val)%3=d.val := by
  decide +kernel

theorem alternatives {d u v w : ℕ} {U V W : ℕ → Prop}
    (hd : d<3) (h : Success d U V W)
    (hu : u<3) (hv : v<3) (hw : w<3) (nu : ¬U u) (nv : ¬V v) (nw : ¬W w) :
    Others U u ∨ Others V v := by
  classical
  by_cases other : Others U u
  · exact .inl other
  unfold Others at other
  push Not at other
  obtain ⟨i,hi,di,ni⟩ := other
  refine .inr ?_
  intro j hj dj
  by_contra nj
  have fail (a b : ℕ) (ha : a<3) (hb : b<3) (na : ¬U a) (nb : ¬V b)
      (e : (a+b+w)%3=d) : False := by
    rcases h a b w ha hb hw e with p|q|r
    · exact na p
    · exact nb q
    · exact nw r
  rcases sums ⟨d,hd⟩ ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩ ⟨i,hi⟩ ⟨j,hj⟩
      (by intro e; exact di (congrArg Fin.val e.symm))
      (by intro e; exact dj (congrArg Fin.val e.symm)) with e|e|e|e
  · exact fail u v hu hv nu nv e
  · exact fail i v hi hv ni nv e
  · exact fail u j hu hj nu nj e
  · exact fail i j hi hj ni nj e

theorem pair {d i j : ℕ} {U V W : ℕ → Prop} (hd : d<3) (h : Success d U V W)
    (hi : i<3) (hj : j<3) (ni : ¬U i) (nj : ¬V j)
    (a : Others U i) (b : Others V j) : Pattern d U V W := by
  refine .inr ⟨i,j,hi,hj,a,b,?_⟩
  rcases h i j ((6+d-i-j)%3) hi hj (Nat.mod_lt _ (by decide)) (by omega) with p|q|r
  · exact (ni p).elim
  · exact (nj q).elim
  · exact r

end PollockPattern

open PollockPattern in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro d U V W hd _
  change Success d U V W ↔ Pattern d U V W ∨ Pattern d V W U ∨ Pattern d W U V
  constructor
  · intro h
    by_cases u : ∀ i : ℕ, i<3 → U i
    · exact .inl (.inl u)
    by_cases v : ∀ i : ℕ, i<3 → V i
    · exact .inr (.inl (.inl v))
    by_cases w : ∀ i : ℕ, i<3 → W i
    · exact .inr (.inr (.inl w))
    push Not at u v w
    obtain ⟨i,hi,ni⟩ := u
    obtain ⟨j,hj,nj⟩ := v
    obtain ⟨k,hk,nk⟩ := w
    have A := pair hd h hi hj ni nj
    have B := pair hd (shift h) hj hk nj nk
    have C := pair hd (shift (shift h)) hk hi nk ni
    rcases alternatives hd h hi hj hk ni nj nk with a|b
    · rcases alternatives hd (shift h) hj hk hi nj nk ni with b|c
      · exact .inl (A a b)
      · exact .inr (.inr (C c a))
    · rcases alternatives hd (shift (shift h)) hk hi hj nk ni nj with c|a
      · exact .inr (.inl (B b c))
      · exact .inl (A a b)
  · rintro (a|b|c)
    · exact use_pattern a
    · exact shift (shift (use_pattern b))
    · exact shift (use_pattern c)
