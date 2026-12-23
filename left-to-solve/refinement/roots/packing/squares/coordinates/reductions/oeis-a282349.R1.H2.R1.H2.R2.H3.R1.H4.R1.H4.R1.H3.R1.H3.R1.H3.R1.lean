import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1

-- Reduction oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3.R1 of oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Local tests on the same 95 forms as in the parent. H1 treats arbitrary
-- exponents and arbitrary scales. H2 uses a common box of side eleven.
-- The converse (shrink) preserves the square partition and every shift.

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1

/-- Arbitrary scale and exponent. Extract one common square before
bounding the three coordinates by 8, 4 or 10 at the respective primes. -/
def H1 : Prop :=
  ∀ A B C : ℕ, B < 49 → C < 145 →
  (49*A+B)*145+C∈([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251) →
  ∀ p h k u L : ℕ, p ∈ [2,3,5] → u % p ≠ 0 →
  (if p=2 then 8 else if p=3 then 4 else 10) ≤ L →
  let e := if p=2 then 3 else 1
  (∃ x y z : ℕ, h*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)]) ↔
  ∃ n x y z : ℕ, 2*n ≤ k ∧ x ≤ L ∧ y ≤ L ∧ z ≤ L ∧
    h*p^(2*n)*(A*x^2+B*y^2+C*z^2) ≡ p^k*u [MOD p^(k+e)]

/-- The finite square cover with three local coordinates in [0,10]
after a common rescaling. The same substitution works at all primes. -/
def H2 : Prop :=
 ∃F:Finset (ℕ×ℕ×ℕ),F.card≤230957∧
 (∀p∈F,60817408≤p.1∧p.1+p.2.2≤122683392∧p.2.1+p.2.2≤268435456)∧
 (∀p∈F,∀q∈F,p.1<q.1+q.2.2→q.1<p.1+p.2.2→p.2.1<q.2.1+q.2.2→q.2.1<p.2.1+p.2.2→p=q)∧
 (∑p∈F,p.2.2^2)=16607023625928704∧
 (∀p∈F,∃k:ℕ,9≤k∧k≤20∧p.2.2=2^k)∧
 ∀y z h:ℕ,(y,z,h)∈F→∀s x e D A B C d:ℕ,
 (s=1∨s=2)→x<5→e<5→(∃a:ℕ,D=a^2%256)→
 A<243→B<243→C<243→A%3=0→B%3=1→C%3=2→d<3→
 let H:=(A+B+C)/3+81*d
 let P:=fun m R:ℕ=>
 ∃W v b n c f g i a k j u r t T Y I:ℕ,
 m=max 6 (b+1+j)∧
 W*v=33554432∧b≤13∧2∣n∧k≤8∧j≤5∧2^k∣2*v∧2^k∣4*W∧
 let q:=3^b
 let w:=W*q
 z+h≤W*n∧W*n≤y+z∧W*n+c=y+z+h∧0<a∧a≤ f∧a≤ g∧a≤ i∧ f*w≤122683392∧g*w≤122683392∧i*w≤122683392∧
 c^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3∧
 (y+h)^3≤c^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3∧
 n*(6*D+1)≡(2*(f+g+i)+12*u)*q [MOD 4*2^k]∧
 n≡v*R+q*T [MOD 3*q*3^j]∧T≡2*(f+g+i) [MOD 3]∧ 2*(A*B+A*C+B*C)≡I+6*H^2 [MOD 3^j]∧H≡R+Y [MOD 3^j]∧
 v*v*(T*I+6*T*Y*Y)+2*q*q*T*T*T≡
 v*v*(2*(f+g+i)*I+12*r)+6*v*q*T*T*Y+4*q*q*(f^3+g^3+i^3) [MOD 3*3^j]∧
 n*(6*x^2+1)+2*n^3*(W*s)^2≡24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q+12*q*t [MOD 5]∧
 ∃A B C h p o l:ℕ,
 B<49∧C<145∧(49*A+B)*145+C∈([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251)∧
 h∣62208∧f*p^2=h*A∧g*o^2=h*B∧i*l^2=h*C∧
 (∀p d Z:ℕ,(p,d,Z)∈[(2,k,u),(3,j,r),(5,1,t)]→
 let e:=if p=2 then 3 else 1
 ∀k u:ℕ,k≤d+1→u<p^e→u%p≠0→
 p^k*u≡Z [MOD p^(min d (k+e))]→
 ∃n x y z:ℕ,2*n≤k∧x≤10∧y≤10∧z≤10∧h*p^(2*n)*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])
 let G:=fun a i:ℕ=>
 let L:=a+243*i
 ∃F:Finset (ℕ×ℕ),
 (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧P a.1 a.2)∧
 (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
 let K:=fun a b c:ℕ=>
 (∀i:ℕ,i<3→G a i)∨
 ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G a k)∧ (∀k:ℕ,k<3→k≠j→G b k)∧G c ((6+d-i-j)%3)
 K A B C∨K B C A∨K C A B

theorem transport {A B C d : ℕ} {P Q : ℕ → ℕ → Prop} (h :
    let G:=fun a i:ℕ =>
    let L:=a+243*i
    ∃F:Finset (ℕ×ℕ),
    (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧P a.1 a.2)∧
    (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
    let K:=fun a b c:ℕ =>
    (∀i:ℕ,i<3→G a i)∨
    ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G a k)∧ (∀k:ℕ,k<3→k≠j→G b k)∧G c ((6+d-i-j)%3)
    K A B C∨K B C A∨K C A B)
    (step : ∀ m R, P m R → Q m R) :
  let G:=fun a i:ℕ =>
  let L:=a+243*i
  ∃F:Finset (ℕ×ℕ),
  (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧Q a.1 a.2)∧
  (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
  let K:=fun a b c:ℕ =>
  (∀i:ℕ,i<3→G a i)∨
  ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G a k)∧ (∀k:ℕ,k<3→k≠j→G b k)∧G c ((6+d-i-j)%3)
  K A B C∨K B C A∨K C A B := by
  intro G K
  let G₀:=fun a i:ℕ =>
  let L:=a+243*i
  ∃F:Finset (ℕ×ℕ),
  (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧P a.1 a.2)∧
  (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
  let K₀:=fun a b c:ℕ =>
  (∀i:ℕ,i<3→G₀ a i)∨
  ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G₀ a k)∧ (∀k:ℕ,k<3→k≠j→G₀ b k)∧G₀ c ((6+d-i-j)%3)
  have gp : ∀ a i : ℕ, G₀ a i → G a i := by
    rintro v i ⟨E,ok,sep,size⟩
    refine ⟨E,?_,sep,size⟩
    intro f hf
    obtain ⟨m,n,o,r,test⟩ := ok f hf
    exact ⟨m,n,o,r,step f.1 f.2 test⟩
  have kp : ∀ a b c : ℕ, K₀ a b c → K a b c := by
    rintro u v w (ok|⟨i,j,hi,hj,f,g,last⟩)
    · exact Or.inl (fun i hi => gp u i (ok i hi))
    · exact Or.inr ⟨i,j,hi,hj,fun k hk ne => gp u k (f k hk ne),
        fun k hk ne => gp v k (g k hk ne),gp w _ last⟩
  exact h.imp (kp A B C) (Or.imp (kp B C A) (kp C A B))

set_option maxHeartbeats 4000000 in
theorem shrink : H1 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 → H2 := by
  rintro valid ⟨F,size,bounds,disjoint,area,sides,cert⟩
  refine ⟨F,size,bounds,disjoint,area,sides,?_⟩
  intro y z h hp s x e D A B C d hs hx he hd a b c a0 b1 c2 d3 H P G K
  let Pre:=fun m R:ℕ =>
    ∃W v b n c f g i a k j u r t T Y I:ℕ,
    m=max 6 (b+1+j)∧
    W*v=33554432∧b≤13∧2∣n∧k≤8∧j≤5∧2^k∣2*v∧2^k∣4*W∧
    let q:=3^b
    let w:=W*q
    z+h≤W*n∧W*n≤y+z∧W*n+c=y+z+h∧0<a∧a≤ f∧a≤ g∧a≤ i∧ f*w≤122683392∧g*w≤122683392∧i*w≤122683392∧
    c^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3∧
    (y+h)^3≤c^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3∧
    n*(6*D+1)≡(2*(f+g+i)+12*u)*q [MOD 4*2^k]∧
    n≡v*R+q*T [MOD 3*q*3^j]∧T≡2*(f+g+i) [MOD 3]∧ 2*(A*B+A*C+B*C)≡I+6*H^2 [MOD 3^j]∧H≡R+Y [MOD 3^j]∧
    v*v*(T*I+6*T*Y*Y)+2*q*q*T*T*T≡
    v*v*(2*(f+g+i)*I+12*r)+6*v*q*T*T*Y+4*q*q*(f^3+g^3+i^3) [MOD 3*3^j]∧
    n*(6*x^2+1)+2*n^3*(W*s)^2≡24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q+12*q*t [MOD 5]∧
    ∃A B C h p o l:ℕ,
    B<49∧C<145∧(49*A+B)*145+C∈([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251)∧
    h∣62208∧f*p^2=h*A∧g*o^2=h*B∧i*l^2=h*C∧
    (∀p d Z:ℕ,(p,d,Z)∈[(2,k,u),(3,j,r),(5,1,t)]→
    let e:=if p=2 then 3 else 1
    ∀k u:ℕ,k≤d+1→u<p^e→u%p≠0→
    p^k*u≡Z [MOD p^(min d (k+e))]→
    ∃x y z:ℕ,h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])
  refine transport (A:=A) (B:=B) (C:=C) (d:=d) (P:=Pre) (Q:=P)
    (cert y z h hp s x e D A B C d hs hx he hd a b c a0 b1 c2 d3) ?_
  rintro m R ⟨W,v,b',n,t',f,g,i,u',k,j,u,r,t,T,Y,I,mm,dv,b13,ev,k8,j5,dv',dw,
    lo,up,eq,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,
    a₁,b₁,c₁,h₁,p,o,l,bl,cl,code,scale,e1,e2,e3,loc⟩
  refine ⟨W,v,b',n,t',f,g,i,u',k,j,u,r,t,T,Y,I,mm,dv,b13,ev,k8,j5,dv',dw,
    lo,up,eq,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,
    a₁,b₁,c₁,h₁,p,o,l,bl,cl,code,scale,e1,e2,e3,?_⟩
  intro q b Z mem e₀ w z₀ h₀ hz₀ unit match₀
  have primes : q ∈ [2,3,5] := by
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at mem ⊢
    tauto
  have cap : (if q=2 then 8 else if q=3 then 4 else 10) ≤ (10:ℕ) := by
    split
    · decide
    · split <;> decide
  exact (valid a₁ b₁ c₁ bl cl code q h₁ w z₀ 10 primes unit cap).mp
    (loc q b Z mem w z₀ h₀ hz₀ unit match₀)

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  rintro valid ⟨F,size,bounds,disjoint,area,sides,cert⟩
  refine ⟨F,size,bounds,disjoint,area,sides,?_⟩
  intro y z h hp s x e D A B C d hs hx he hd a b c a0 b1 c2 d3 H P G K
  let Pre:=fun m R:ℕ=>
    ∃W v b n c f g i a k j u r t T Y I:ℕ,
    m=max 6 (b+1+j)∧
    W*v=33554432∧b≤13∧2∣n∧k≤8∧j≤5∧2^k∣2*v∧2^k∣4*W∧
    let q:=3^b
    let w:=W*q
    z+h≤W*n∧W*n≤y+z∧W*n+c=y+z+h∧0<a∧a≤ f∧a≤ g∧a≤ i∧ f*w≤122683392∧g*w≤122683392∧i*w≤122683392∧
    c^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3∧
    (y+h)^3≤c^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3∧
    n*(6*D+1)≡(2*(f+g+i)+12*u)*q [MOD 4*2^k]∧
    n≡v*R+q*T [MOD 3*q*3^j]∧T≡2*(f+g+i) [MOD 3]∧ 2*(A*B+A*C+B*C)≡I+6*H^2 [MOD 3^j]∧H≡R+Y [MOD 3^j]∧
    v*v*(T*I+6*T*Y*Y)+2*q*q*T*T*T≡
    v*v*(2*(f+g+i)*I+12*r)+6*v*q*T*T*Y+4*q*q*(f^3+g^3+i^3) [MOD 3*3^j]∧
    n*(6*x^2+1)+2*n^3*(W*s)^2≡24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q+12*q*t [MOD 5]∧
    ∃A B C h p o l:ℕ,
    B<49∧C<145∧(49*A+B)*145+C∈([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251)∧
    h∣62208∧f*p^2=h*A∧g*o^2=h*B∧i*l^2=h*C∧
    (∀p d Z:ℕ,(p,d,Z)∈[(2,k,u),(3,j,r),(5,1,t)]→
    let e:=if p=2 then 3 else 1
    ∀k u:ℕ,k≤d+1→u<p^e→u%p≠0→
    p^k*u≡Z [MOD p^(min d (k+e))]→
    ∃n x y z:ℕ,2*n≤k∧x≤10∧y≤10∧z≤10∧h*p^(2*n)*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])
  refine transport (A:=A) (B:=B) (C:=C) (d:=d) (P:=Pre) (Q:=P)
    (cert y z h hp s x e D A B C d hs hx he hd a b c a0 b1 c2 d3) ?_
  rintro m R ⟨W,v,b',n,t',f,g,i,u',k,j,u,r,t,T,Y,I,mm,dv,b13,ev,k8,j5,dv',dw,
    lo,up,eq,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,
    a₁,b₁,c₁,h₁,p,o,l,bl,cl,code,scale,e1,e2,e3,loc⟩
  refine ⟨W,v,b',n,t',f,g,i,u',k,j,u,r,t,T,Y,I,mm,dv,b13,ev,k8,j5,dv',dw,
    lo,up,eq,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,
    a₁,b₁,c₁,h₁,p,o,l,bl,cl,code,scale,e1,e2,e3,?_⟩
  intro q b Z mem e₀ w z₀ h₀ hz₀ unit match₀
  have primes : q ∈ [2,3,5] := by
    simp only [List.mem_cons,List.not_mem_nil,Prod.mk.injEq,or_false] at mem ⊢
    tauto
  have cap : (if q=2 then 8 else if q=3 then 4 else 10) ≤ (10:ℕ) := by
    split
    · decide
    · split <;> decide
  exact (valid a₁ b₁ c₁ bl cl code q h₁ w z₀ 10 primes unit cap).mpr
    (loc q b Z mem w z₀ h₀ hz₀ unit match₀)

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
