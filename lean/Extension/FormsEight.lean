import RotationParity
import SplitRows

/-!
The exceptional residue 1 modulo 8 in three regularity proofs.
In the first two cases the ordinary three-square form supplies the
starting vector, and in the third case x² + y² + 2z² supplies it.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Octahedral.Split
open Transfer Binary Rotation

theorem square_first {n b c : ℕ} (h : IsSquare n) : Represented (1,b,c) n := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨w,0,0,by simp [val,sq]⟩

theorem orient_one {n : ℕ} (hn : n%8 = 1) (r : Represented (1,1,1) n) :
    ∃ x y z : ℤ, (n:ℤ) = form 1 x y z ∧ x%2 = 1 ∧ y%2 = 0 ∧ z%2 = 0 := by
  obtain ⟨x,y,z,e⟩ := toSigned r
  norm_num at e
  have := sq4 x
  have := sq4 y
  have := sq4 z
  by_cases hx : x%2 = 1
  · exact ⟨x,y,z,by simpa [form] using e,hx,by omega,by omega⟩
  by_cases hy : y%2 = 1
  · exact ⟨y,x,z,by rw [e]; unfold form; ring,hy,by omega,by omega⟩
  exact ⟨z,x,y,by rw [e]; unfold form; ring,by omega,by omega,by omega⟩

theorem both_one {n : ℕ} (hn : n%8 = 1) (hs : ¬IsSquare n)
    (r : Represented (1,1,1) n) (t : ℤ) (ht : t = 0 ∨ t = 2) :
    ∃ x y z : ℤ, (n:ℤ) = form 1 x y z ∧ y%4 = t ∧ z%4 = t := by
  obtain ⟨x,y,z,e,hx,hy,hz⟩ := orient_one hn r
  have h : (y%4 = 0 ∧ z%4 = 0) ∨ (y%4 = 2 ∧ z%4 = 2) := by
    have := sq8 x
    have := sq8 y
    have := sq8 z
    unfold form at e
    omega
  by_cases hy' : y%4 = t
  · exact ⟨x,y,z,e,hy',by omega⟩
  obtain ⟨q,a,b,c,hq,hr⟩ := rotate8 (L:=1) hn hs (Or.inl rfl) e
  obtain ⟨hb,hc⟩ := flip_one hq hx hy hz hr
  exact ⟨a,b,c,e.trans hr.1,by omega,by omega⟩

theorem row_1_1_16 : Regular (1,1,16) := by
  intro n h
  by_cases hn : n%8 = 1
  · by_cases hs : IsSquare n
    · exact square_first hs
    have loc : Local (1,1,1) n :=
      embedding (f:=(1,1,16)) ((1,0,0),(0,1,0),(0,0,4)) (by decide +kernel) h
    obtain ⟨x,y,z,e,_,hz⟩ := both_one hn hs (reg_1_1_1 n loc) 0 (Or.inl rfl)
    obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr hz
    refine signed x y w ?_
    rw [e,hw]
    unfold form
    norm_num
    ring
  · exact other_1_1_16 h hn

theorem row_1_2_32 : Regular (1,2,32) := by
  intro n h
  by_cases hn : n%8 = 1
  · by_cases hs : IsSquare n
    · exact square_first hs
    have loc : Local (1,1,1) n :=
      embedding (f:=(1,2,32)) ((1,0,0),(0,1,4),(0,1,-4)) (by decide +kernel) h
    obtain ⟨x,y,z,e,hy,hz⟩ := both_one hn hs (reg_1_1_1 n loc) 2 (Or.inr rfl)
    obtain ⟨v,hv,h8⟩ : ∃ v : ℤ, v^2 = z^2 ∧ (y-v)%8 = 0 := by
      by_cases h' : (y-z)%8 = 0
      · exact ⟨z,rfl,h'⟩
      exact ⟨-z,by ring,by omega⟩
    obtain ⟨w,hw⟩ := Int.dvd_iff_emod_eq_zero.mpr h8
    refine signed x (v+4*w) w ?_
    rw [e]
    unfold form
    rw [← hv,show y = 8*w+v by omega]
    norm_num
    ring
  · exact other_1_2_32 h hn

theorem orient_two {n : ℕ} (hn : n%8 = 1) (r : Represented (1,1,2) n) :
    ∃ x y z : ℤ, (n:ℤ) = form 2 x y z ∧ x%2 = 0 ∧ y%2 = 1 ∧ z%4 = 0 := by
  obtain ⟨y,z,x,e⟩ := toSigned r
  norm_num at e
  have := sq8 x
  have := sq8 y
  have := sq8 z
  by_cases hy : y%2 = 1
  · exact ⟨x,y,z,by rw [e]; unfold form; ring,by omega,hy,by omega⟩
  exact ⟨x,z,y,by rw [e]; unfold form; ring,by omega,by omega,by omega⟩

theorem row_1_8_64 : Regular (1,8,64) := by
  intro n h
  by_cases hn : n%8 = 1
  · by_cases hs : IsSquare n
    · exact square_first hs
    have loc : Local (1,1,2) n :=
      embedding (f:=(1,8,64)) ((1,0,0),(0,0,8),(0,2,0)) (by decide +kernel) h
    obtain ⟨x,y,z,e,hx,hy,hz⟩ := orient_two hn (reg_1_1_2 n loc)
    obtain ⟨a,b,c,e',hc⟩ : ∃ a b c : ℤ, (n:ℤ) = form 2 a b c ∧ c%8 = 0 := by
      by_cases h8 : z%8 = 0
      · exact ⟨x,y,z,e,h8⟩
      obtain ⟨q,a,b,c,hq,hr⟩ := rotate8 (L:=2) hn hs (Or.inr rfl) e
      have hh := flip_two hq hx hy hz hr
      exact ⟨a,b,c,e.trans hr.1,by omega⟩
    unfold form at e'
    have ha : a%2 = 0 := by
      have := sq4 a
      have := sq4 b
      have := sq4 c
      omega
    obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr ha
    obtain ⟨v,hv⟩ := Int.dvd_iff_emod_eq_zero.mpr hc
    refine signed b u v ?_
    rw [e',hu,hv]
    norm_num
    ring
  · exact other_1_8_64 h hn

end Octahedral.Split
