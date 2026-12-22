import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1

-- Reduction oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1 of oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Separate the two-adic derivative from the odd parameters. Test only
-- the precision needed at each prime, then reconstruct the full quotient.
-- One form and substitution must work before the exact quotient is chosen.
-- There are 44 possible values D=X^2 mod 256. The sign of the scale at
-- each odd prime is independent. The grid keeps a simultaneous substitution.
-- Triples are encoded as (49*A+B)*145+C, with B<49 and C<145.
-- The two explicit lists are compared inside Lean below.
-- Based on my independent verification branch, specifically GridCRT,
-- GridPoint, GridTwo and GridJoin, at the following fixed revision.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/64fde956331904cdc073b6b91d1b5d90c5388cb0

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1

def H1 : Prop :=
  ∀ S X E : ℕ, S%3≠0 → S%5≠0 →
    ∃ s x e : ℕ, s<5811307335 ∧ x<1937102445 ∧ e<1937102445 ∧
      s%3=1 ∧ (s%5=1 ∨ s%5=2) ∧
      ∀ W v n q f g i M r : ℕ, M ∣ 5811307335 →
      n*(6*x^2+1)+2*n^3*(W*s)^2 ≡
      24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q+12*q*r [MOD M] →
      n*(6*X^2+1)+2*n^3*(W*S)^2 ≡
      24*v*E+6*X*n^2*(W*S)+4*(f^3+g^3+i^3)*q^3*(W*S)^2+2*(f+g+i)*q+12*q*r [MOD M]

def H2 : Prop :=
  ∀ W v b n k j u r t f g i S X E D : ℕ, W*v=33554432 → S%2=0 → D=X^2%256 →
    2∣n → k≤8 → j≤5 → 2^k∣2*v → 2^k∣4*W →
    let q:=3^b
    let L:=n*(6*X^2+1)+2*n^3*(W*S)^2
    let T:=24*v*E+6*X*n^2*(W*S)+4*(f^3+g^3+i^3)*q^3*(W*S)^2+2*(f+g+i)*q
    n*(6*D+1) ≡ (2*(f+g+i)+12*u)*q [MOD 4*2^k] → L ≡ T+12*q*r [MOD 3*q*3^j] →
    L ≡ T+12*q*t [MOD 5] →
    ∃ m : ℕ, m<311040 ∧ m≡u [MOD 2^k] ∧ m≡r [MOD 3^j] ∧ m≡t [MOD 5] ∧
      (W*n)*(6*X^2+1)+2*(W*n)^3*S^2 ≡
      805306368*E+6*X*(W*n)^2*S+4*(f^3+g^3+i^3)*(W*q)^3*S^2+
      2*(f+g+i)*(W*q)+12*(W*q)*m [MOD 12*(W*q)*311040]

def H3 : Prop :=
  ∀ p d D R m A B C h : ℕ, d≤D → m≡R [MOD p^d] →
    let e:=if p=2 then 3 else 1
    (∀ k u : ℕ, k≤d+1 → u<p^e → u%p≠0 →
      p^k*u≡R [MOD p^(min d (k+e))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)]) →
    ∀ k u : ℕ, k≤D+1 → u<p^e → u%p≠0 →
      p^k*u≡m [MOD p^(min D (k+e))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)]

def H4 : Prop :=
  ∀ y z s x e D:ℕ, 60817408≤y → y<122683392 → z<268435456 →
    s<5811307335 → x<1937102445 → e<1937102445 →
    s%3=1 → (s%5=1∨s%5=2) → (∃ a:ℕ,D=a^2%256) →
    ¬(∃ i j v w c : ℕ, v*w=33554432 ∧ 16∣w ∧ i*w≤122683392 ∧
      ((i=2 ∧ (j%8=4 ∨ j%32=0 ∧ v%4=0)) ∨
      (v%2=0 ∧ ((i=1 ∧ (j%16=2 ∨ j%16=14)) ∨
      (i=4 ∧ j%16=8) ∨ (i=8 ∧ j%16=0)))) ∧ z<j*w ∧ j*w+c=y+z ∧
      (c+1)^3+2*(2+i^3)*w^3+536870912≤y^3 ∧
      (y+1)^3≤(c+1)^3+(2*(2+i^3)+6)*w^3) →
    ∃ W v b n c f g i a k j u r t:ℕ,
    W*v=33554432 ∧ b≤13 ∧ 2∣n ∧ k≤8 ∧ j≤5 ∧ 2^k∣2*v ∧ 2^k∣4*W ∧
    let q:=3^b
    let w:=W*q
    z<W*n ∧ W*n+c=y+z ∧ 0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w≤122683392 ∧ g*w≤122683392 ∧ i*w≤122683392 ∧
    (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3 ∧
    (y+1)^3≤(c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
    let L:=n*(6*x^2+1)+2*n^3*(W*s)^2
    let T:=24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q
    n*(6*D+1)≡(2*(f+g+i)+12*u)*q [MOD 4*2^k] ∧
    L≡T+12*q*r [MOD 3*q*3^j] ∧ L≡T+12*q*t [MOD 5] ∧
    ∃ A B C h p o l:ℕ,
    B<49 ∧ C<145 ∧ (49*A+B)*145+C∈[7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] ∧
    h∣62208 ∧ f*p^2=h*A ∧ g*o^2=h*B ∧ i*l^2=h*C ∧
    (∀ p d R : ℕ, (p,d,R)∈[(2,k,u),(3,j,r),(5,1,t)] →
      let e := if p=2 then 3 else 1
      ∀ k u : ℕ, k≤d+1 → u<p^e → u%p≠0 →
      p^k*u≡R [MOD p^(min d (k+e))] →
      ∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem decode_triple {A B C : ℕ} (hb : B<49) (hc : C<145)
    (h : (49*A+B)*145+C ∈ [7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039]) :
    (A,B,C) ∈ [(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),(1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),(1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),(1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),(1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),(1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),(1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),(1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),(1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),(2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),(3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),(3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),(5,8,24),(5,8,40),(8,9,24),(8,15,24)] := by
  let triples : List (ℕ × ℕ × ℕ) := [(1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),(1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),(1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),(1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),(1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),(1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),(1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),(1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),(1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),(1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),(2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),(3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),(3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),(5,8,24),(5,8,40),(8,9,24),(8,15,24)]
  let code := fun a : ℕ × ℕ × ℕ => (49*a.1+a.2.1)*145+a.2.2
  have eq : triples.map code = [7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] := by decide +revert
  have bounds : ∀ t ∈ triples, t.2.1<49 ∧ t.2.2<145 := by decide +revert
  rw [← eq] at h
  obtain ⟨⟨a,b,c⟩,mem,heq⟩ := List.mem_map.mp h
  obtain ⟨b1,c1⟩ := bounds _ mem
  change (49*a+b)*145+c=(49*A+B)*145+C at heq
  change b<49 at b1
  change c<145 at c1
  have ha : a=A := by omega
  have hb' : b=B := by omega
  have hc' : c=C := by omega
  subst a b c
  exact mem

set_option maxHeartbeats 2200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1.H4 := by
  intro odd combine extendDigits grid y z S X E hy hy' hz _ _ _ h2 h3 h5 out
  obtain ⟨s,x,e,hs,hx,he,s3,s5,move⟩ := odd S X E h3 h5
  obtain ⟨W,v,b,n,c,f,g,i,a,k,j,u,r,t,scale,b13,hn,k8,j5,dv,dw,
    lo,cval,ap,af,ag,ai,lf,lg,li,low,high,bin,three,five,A,B,C,h,p,o,l,lb,lc,inList,hdiv,aa,ab,ac,tests⟩ :=
    grid y z s x e (X^2%256) hy hy' hz hs hx he s3 s5 ⟨X,rfl⟩ out
  have power : 3*3^b*3^j ∣ 5811307335 :=
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 3 b13))
      (Nat.pow_dvd_pow 3 j5)).trans (by decide)
  have hthree := move W v n (3^b) f g i _ r power three
  have hfive := move W v n (3^b) f g i 5 t (by decide) five
  obtain ⟨m,mlo,m2,m3,m5,cong⟩ :=
    combine W v b n k j u r t f g i S X E (X^2%256) scale h2 rfl hn k8 j5 dv dw bin hthree hfive
  have hd : W*3^b ∣ 53496602689536 :=
    Nat.mul_dvd_mul (show W∣33554432 from ⟨v,scale.symm⟩) (Nat.pow_dvd_pow 3 b13)
  refine ⟨W*3^b,W*n,c,f,g,i,a,m,A,B,C,h,p,o,l,Nat.pos_of_dvd_of_pos hd (by decide),
    hd,lo,cval,ap,af,ag,ai,lf,lg,li,low,high,mlo,cong,
    decode_triple lb lc inList,hdiv,aa,ab,ac,?_⟩
  intro P d pd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pd
  rcases pd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact extendDigits 2 k 8 u m A B C h k8 m2 (tests 2 k u (by simp))
  · exact extendDigits 3 j 5 r m A B C h j5 m3 (tests 3 j r (by simp))
  · exact extendDigits 5 1 1 t m A B C h le_rfl m5 (tests 5 1 t (by simp))

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1
