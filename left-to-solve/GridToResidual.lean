import LtsAssembly
import GridSound
import GridCertificate
namespace PollockReverse

theorem get_digits {A B C h r p d : ℕ} (hp : Nat.Prime p) (e : ℕ)
    (all : ∀ t : ℕ, t < p^(d+1+e) → t%p^d=r%p^d →
      ∃ x y z : ℕ, x < p^(d+1+e) ∧ y < p^(d+1+e) ∧ z < p^(d+1+e) ∧
        (h*(A*x^2+B*y^2+C*z^2))%p^(d+1+e)=t)
    (k u : ℕ) (hk : k ≤ d+1) (hu : u < p^e) (_unit : u%p ≠ 0)
    (hc : p^k*u ≡ r [MOD p^(min d (k+e))]) :
    ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)] := by
  let m := p^(d+1+e)
  have lower : p^d ∣ m := pow_dvd_pow _ (by omega)
  have upper : p^(k+e) ∣ m := pow_dvd_pow _ (by omega)
  have lift (t : ℕ) (ht : t < m) (hr : t%p^d=r%p^d)
      (he : t ≡ p^k*u [MOD p^(k+e)]) :
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)] := by
    obtain ⟨x,y,z,_,_,_,hx⟩ := all t ht hr
    have hm : h*(A*x^2+B*y^2+C*z^2) ≡ t [MOD m] :=
      hx.trans (Nat.mod_eq_of_lt ht).symm
    exact ⟨x,y,z,(hm.of_dvd upper).trans he⟩
  rcases le_total d (k+e) with hd|hd
  · rw [min_eq_left hd] at hc
    have ht : p^k*u < p^(k+e) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_pos_left hu (pow_pos hp.pos _)
    exact lift (p^k*u) (ht.trans_le (Nat.le_of_dvd (pow_pos hp.pos _) upper)) hc (Nat.ModEq.refl _)
  · rw [min_eq_right hd] at hc
    exact lift (r%m) (Nat.mod_lt _ (pow_pos hp.pos _)) (Nat.mod_mod_of_dvd _ lower)
      (((Nat.mod_modEq r m).of_dvd upper).trans hc.symm)

end PollockReverse


theorem PollockReplay.residual : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4 := by
  intro y z S X E hy hy' hz hs hx he h2 h3 h5 _
  clear hs hx he
  obtain ⟨w,J,c,f,g,i,a,r,A,B,C,h,p,q,l,hw,divw,hj,hc,ha,hf,hg,hi,
    hf',hg',hi',lo,up,hr,hm,inList,divh,hp,hq,hl,two,three,five⟩ :=
    Octahedral.Grid.paper_point_implies_point
      (Octahedral.Grid.full_grid (X:=X) (E:=E) Octahedral.Grid.all_tiles hy hy' hz h2 h3 h5)
  refine ⟨w,J,c,f,g,i,a,r,A,B,C,h,p,q,l,hw,divw,hj,hc,ha,hf,hg,hi,
    hf',hg',hi',lo,up,hr,hm,inList,divh,hp,hq,hl,?_⟩
  intro p d pd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pd
  rcases pd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact PollockReverse.get_digits (d:=8) Nat.prime_two 3 two
  · exact PollockReverse.get_digits (d:=5) (by decide : Nat.Prime 3) 1 three
  · exact PollockReverse.get_digits (d:=1) (by decide : Nat.Prime 5) 1 five

theorem PollockReplay.cover : OMA.R_oeis_a282349_R1_H2_R1_H2_R2.H3 := by
  exact LtsAssembly.reduce_cover PollockReplay.residual

theorem PollockReplay.first : type_of% @OMA.S_oeis_a282349.main := by
  exact LtsAssembly.from_residual PollockReplay.residual

theorem PollockReplay.second : type_of% @OMA.S_oeis_a131280.main := by
  exact LtsAssembly.second_from_residual PollockReplay.residual
