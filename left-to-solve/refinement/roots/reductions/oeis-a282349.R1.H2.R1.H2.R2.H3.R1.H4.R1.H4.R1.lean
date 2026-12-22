import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1

-- Reduction oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1 of oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- The three roots have distinct residues modulo 3. Keep six digits of
-- each root. After choosing one prefix it suffices to cover every lift
-- of that prefix, regardless of the higher digits of the other two.
-- The coefficient indices are the same 95 mixed-radix codes as in the parent.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/01ded071c0dcc02a7be22ce56c660b59c63e7eb1/left-to-solve/refinement

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ S X E : ℕ, S%3=1 →
    ∃ P H a b c : ℕ,
    P*(33554432*S)^2 ≡ 1 [MOD 3^19] ∧ H*(33554432*S) ≡ X [MOD 3^19] ∧
    a%3=0 ∧ b%3=1 ∧ c%3=2 ∧ a+b+c ≡ 3*H [MOD 3^19] ∧
    2*(a*b+a*c+b*c) ≡ P+6*H^2 [MOD 3^19] ∧
    ∀ r : ℕ, r∈[a,b,c] →
      (P+6*H^2)*r+2*r^3 ≡ 6*H*r^2+24*P*E [MOD 3^19]

def H2 : Prop :=
  ∀ W v b n j S X E P H R U D p Y T m : ℕ,
    W*v=33554432 → b≤13 → j≤5 →
    P*(33554432*S)^2 ≡ 1 [MOD 3^19] → H*(33554432*S) ≡ X [MOD 3^19] →
    (P+6*H^2)*R+2*R^3 ≡ 6*H*R^2+24*P*E [MOD 3^19] →
    let q:=3^b
    n ≡ v*R+q*T [MOD 3*q*3^j] → T ≡ 2*U [MOD 3] →
    P ≡ p [MOD 3^j] → H ≡ R+Y [MOD 3^j] →
    v*v*(T*p+6*T*Y*Y)+2*q*q*T*T*T ≡
      v*v*(2*U*p+12*m)+6*v*q*T*T*Y+4*q*q*D [MOD 3*3^j] →
    n*(6*X^2+1)+2*n^3*(W*S)^2 ≡ 24*v*E+6*X*n^2*(W*S)+4*D*q^3*(W*S)^2+
      2*U*q+12*q*(m*(33554432*S)^2) [MOD 3*q*3^j]

def H3 : Prop :=
  ∀ y z s x e D A0 B0 C0:ℕ, 60817408≤y → y<122683392 → z<268435456 →
    (s=1∨s=2) → x<5 → e<5 → (∃ a:ℕ,D=a^2%256) →
    A0<729 → B0<729 → C0<729 → A0%3=0 → B0%3=1 → C0%3=2 →
    let H:=(A0+B0+C0)/3
    ∃ L ∈ [A0,B0,C0], ∀ R:ℕ,R<3^19 → R%729=L →
    ∃ W v b n c f g i a k j u r t T Y P0:ℕ,
    W*v=33554432 ∧ b≤13 ∧ 2∣n ∧ k≤8 ∧ j≤5 ∧ 2^k∣2*v ∧ 2^k∣4*W ∧
    let q:=3^b
    let w:=W*q
    z<W*n ∧ W*n+c=y+z ∧ 0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w≤122683392 ∧ g*w≤122683392 ∧ i*w≤122683392 ∧
    (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3 ∧
    (y+1)^3≤(c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
    let F:=24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q
    n*(6*D+1)≡(2*(f+g+i)+12*u)*q [MOD 4*2^k] ∧
    n≡v*R+q*T [MOD 3*q*3^j] ∧ T≡2*(f+g+i) [MOD 3] ∧
    2*(A0*B0+A0*C0+B0*C0)≡P0+6*H^2 [MOD 3^j] ∧ H≡R+Y [MOD 3^j] ∧
    v*v*(T*P0+6*T*Y*Y)+2*q*q*T*T*T≡
      v*v*(2*(f+g+i)*P0+12*r)+6*v*q*T*T*Y+4*q*q*(f^3+g^3+i^3) [MOD 3*3^j] ∧
    n*(6*x^2+1)+2*n^3*(W*s)^2≡F+12*q*t [MOD 5] ∧
    ∃ A B C h p o l:ℕ,
    B<49 ∧ C<145 ∧ (49*A+B)*145+C∈[7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] ∧
    h∣62208 ∧ f*p^2=h*A ∧ g*o^2=h*B ∧ i*l^2=h*C ∧
    (∀ p d Z : ℕ, (p,d,Z)∈[(2,k,u),(3,j,r),(5,1,t)] →
      let e := if p=2 then 3 else 1
      ∀ k u : ℕ, k≤d+1 → u<p^e → u%p≠0 →
      p^k*u≡Z [MOD p^(min d (k+e))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])

theorem unit_class (S j k u r : ℕ) (hs : S%3≠0)
    (h : 3^k*u ≡ r*S^2 [MOD 3^(min j (k+1))]) :
    3^k*u ≡ r [MOD 3^(min j (k+1))] := by
  have cp : S.Coprime 3 := by
    rcases Nat.coprime_or_dvd_of_prime Nat.prime_three S with g|g
    · exact g.symm
    exact (hs (Nat.mod_eq_zero_of_dvd g)).elim
  have square : S^2 ≡ 1 [MOD 3] := by
    refine ((Nat.mod_modEq S 3).symm.pow 2).trans ?_
    rcases (show S%3=1 ∨ S%3=2 by omega) with z|z <;> rw [z] <;> decide
  have low : 3^k*u*S^2 ≡ 3^k*u [MOD 3^(min j (k+1))] := by
    have eq := (((square.mul_right u).mul_left' (3^k))).of_dvd
      (show 3^(min j (k+1)) ∣ 3^k*3 by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow 3 (min_le_right _ _))
    rwa [one_mul,mul_comm (S^2),← mul_assoc] at eq
  apply Nat.ModEq.cancel_left_of_coprime ((cp.symm.pow_right 2).pow_left (min j (k+1)))
  rw [mul_comm (S^2),mul_comm (S^2)]
  exact low.trans h

theorem low_data {a b c H P p j : ℕ} (hj : j≤5) (ha : a%3=0) (hb : b%3=1)
    (hc : c%3=2) (sum : a+b+c ≡ 3*H [MOD 3^19])
    (quad : 2*(a*b+a*c+b*c) ≡ P+6*H^2 [MOD 3^19]) :
    let A:=a%729
    let B:=b%729
    let C:=c%729
    let K:=(A+B+C)/3
    2*(A*B+A*C+B*C) ≡ p+6*K^2 [MOD 3^j] →
    H ≡ K [MOD 3^j] ∧ P ≡ p [MOD 3^j] := by
  intro A B C K q
  have mh : 3^j ∣ 243 := Nat.pow_dvd_pow 3 hj
  have d : 3 ∣ A+B+C := by
    unfold A B C
    omega
  have sm : A+B+C ≡ 3*H [MOD 729] :=
    (((Nat.mod_modEq a _).add (Nat.mod_modEq b _)).add
      (Nat.mod_modEq c _)).trans (sum.of_dvd (by decide))
  have e : K ≡ H [MOD 243] :=
    Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0)
      (show 3*K ≡ 3*H [MOD 3*243] by rw [show 3*K=A+B+C from Nat.mul_div_cancel' d]; exact sm)
  have a1 : A ≡ a [MOD 3^j] := (Nat.mod_modEq a 729).of_dvd (mh.trans (by decide))
  have b1 : B ≡ b [MOD 3^j] := (Nat.mod_modEq b 729).of_dvd (mh.trans (by decide))
  have c1 : C ≡ c [MOD 3^j] := (Nat.mod_modEq c 729).of_dvd (mh.trans (by decide))
  have lhs := (((a1.mul b1).add (a1.mul c1)).add (b1.mul c1)).mul_left 2
  have rhs := q.symm.trans (lhs.trans (quad.of_dvd (mh.trans (by decide))))
  exact ⟨(e.of_dvd mh).symm, (Nat.ModEq.add_right_cancel (((e.of_dvd mh).pow 2).mul_left 6) rhs).symm⟩

theorem five {n W v q U F t s x e : ℕ}
    (mod5 : n*(6*(x%5)^2+1)+2*n^3*(W*(s%5))^2 ≡
      24*v*(e%5)+6*(x%5)*n^2*(W*(s%5))+4*F*q^3*(W*(s%5))^2+2*U*q+12*q*t [MOD 5]) :
    n*(6*x^2+1)+2*n^3*(W*s)^2 ≡
      24*v*e+6*x*n^2*(W*s)+4*F*q^3*(W*s)^2+2*U*q+12*q*t [MOD 5] := by
  have hs := (Nat.mod_modEq s 5).mul_left W
  have hx := Nat.mod_modEq x 5
  have l := ((((hx.pow 2).mul_left 6).add_right 1).mul_left n).add
    ((hs.pow 2).mul_left (2*n^3))
  have hi := ((((Nat.mod_modEq e 5).mul_left (24*v)).add
    (((hx.mul_left 6).mul_right (n^2)).mul hs))).add ((hs.pow 2).mul_left (4*F*q^3))
  exact l.symm.trans (mod5.trans ((hi.add_right _).add_right _))

set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1.H4 := by
  intro make undo grid y z S X E D hy hy' hz _ _ _ s3 s5 square _
  obtain ⟨P,H,A,B,C,inv,fixed,a0,b1,c2,sum,quad,root⟩ := make S X E s3
  obtain ⟨L,mL,allR⟩ :=
    grid y z (S%5) (X%5) (E%5) D (A%729) (B%729) (C%729) hy hy' hz s5
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) square
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729),a0])
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729),b1])
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 729),c2])
  have pre : ∃ R ∈ [A,B,C], R%729=L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mL
    rcases mL with d|d|d
    · exact ⟨A,by simp,d.symm⟩
    · exact ⟨B,by simp,d.symm⟩
    · exact ⟨C,by simp,d.symm⟩
  obtain ⟨R,mem,er⟩ := pre
  obtain ⟨W,v,b,n,c,f,g,i,a,k,j,u,r,t,T,Y,p,hv,b13,even,k8,j5,dv,dw,lo,ce,pa,
      af,ag,ai,wf,wg,wi,low,high,bin,ns,ts,qq,hp,test,ff,A',B',C',h,l,o,l',
      lb,lc,codes,hd,aa,ab,ac,localTest⟩ :=
    allR (R%3^19) (Nat.mod_lt _ (by decide))
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 729 ∣ 3^19),er])
  have dj : 3^j ∣ 3^19 := Nat.pow_dvd_pow 3 (by omega)
  have dm : 3*3^b*3^j ∣ 3^19 := by
    rw [← pow_succ',← pow_add]
    exact Nat.pow_dvd_pow 3 (by omega)
  obtain ⟨hh,pp⟩ := low_data j5 a0 b1 c2 sum quad qq
  have n' := ns.trans ((((Nat.mod_modEq R (3^19)).of_dvd dm).mul_left v).add_right _)
  have h' := (hh.trans hp).trans (((Nat.mod_modEq R (3^19)).of_dvd dj).add_right Y)
  have pass3 := undo W v b n j S X E P H R (f+g+i) (f^3+g^3+i^3) p Y T r
    hv b13 j5 inv fixed (root R mem) n' ts pp h' test
  have cp : (33554432*S)%3 ≠ 0 := by rw [Nat.mul_mod,s3]; decide
  refine ⟨W,v,b,n,c,f,g,i,a,k,j,u,r*(33554432*S)^2,t,hv,b13,even,k8,j5,dv,dw,lo,ce,pa,
    af,ag,ai,wf,wg,wi,low,high,bin,pass3,five ff,A',B',C',h,l,o,l',
    lb,lc,codes,hd,aa,ab,ac,?_⟩
  intro prime d Z hz'
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hz'
  rcases hz' with ⟨rfl,hd',hz''⟩|⟨rfl,hd',hz''⟩|⟨rfl,hd',hz''⟩ <;> subst d <;> subst Z
  · exact localTest 2 k u (by simp)
  · intro _ ell v' le uv unit rep
    exact localTest 3 j r (by simp) ell v' le uv unit (unit_class _ _ _ _ _ cp rep)
  · exact localTest 5 1 t (by simp)

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1
