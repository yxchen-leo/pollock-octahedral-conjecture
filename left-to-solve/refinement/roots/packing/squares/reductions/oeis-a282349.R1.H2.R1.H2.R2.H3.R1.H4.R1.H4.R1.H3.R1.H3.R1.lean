import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1

-- Reduction oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3.R1 of oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- Disjoint squares of varying side lengths replace 16,607,023,625,928,704
-- individual lattice points. A square uses a single arithmetic witness
-- per residue class at its two extreme corners. The cubic interpolation
-- and area count are independent of the ternary and dyadic tests.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/547abc5ca5e576d2bcf391119d2b92681093ee95/left-to-solve/refinement/roots/packing

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-- Interpolate the two cubic inequalities on an integer square.
Here c is the common diagonal coordinate of the two extreme corners. -/
def H1 : Prop :=
  ∀ y z Y Z h J c L U : ℕ, Y ≤ y → y < Y+h → Z ≤ z → z < Z+h →
    Z+h ≤ J → J ≤ Y+Z → J+c = Y+Z+h →
    c^3+L ≤ Y^3 → (Y+h)^3 ≤ c^3+U →
    ∃ b : ℕ, z < J ∧ J+b=y+z ∧ (b+1)^3+L ≤ y^3 ∧ (y+1)^3 ≤ (b+1)^3+U

/-- Count lattice points in a family of disjoint half-open squares. -/
def H2 : Prop :=
  ∀ (Y M N : ℕ) (F : Finset (ℕ × ℕ × ℕ)),
    (∀ p ∈ F, Y ≤ p.1 ∧ p.1+p.2.2 ≤ M ∧ p.2.1+p.2.2 ≤ N) →
    (∀ p ∈ F, ∀ q ∈ F, ∀ y z : ℕ,
      p.1 ≤ y → y < p.1+p.2.2 → p.2.1 ≤ z → z < p.2.1+p.2.2 →
      q.1 ≤ y → y < q.1+q.2.2 → q.2.1 ≤ z → z < q.2.1+q.2.2 → p=q) →
    (∑ p ∈ F, p.2.2^2) = (M-Y)*N →
    ∀ y z : ℕ, Y ≤ y → y < M → z < N →
      ∃ p ∈ F, p.1 ≤ y ∧ y < p.1+p.2.2 ∧ p.2.1 ≤ z ∧ z < p.2.1+p.2.2

-- The catalogue below is the increasing list of 95 codes in the parent.
-- Starting at 7251, scanl adds the successive positive differences.
-- The equality of these two encodings is checked by the kernel.
/-- One partition, chosen before any modular parameters. Only opposite
corners enter the arithmetic tests. The powers of two are side lengths. -/
def H3 : Prop :=
  ∃F:Finset (ℕ×ℕ×ℕ),F.card≤230957∧
  (∀p∈F,60817408≤p.1∧p.1+p.2.2≤122683392∧p.2.1+p.2.2≤268435456)∧
  (∀p∈F,∀q∈F,p.1<q.1+q.2.2→q.1<p.1+p.2.2→p.2.1<q.2.1+q.2.2→q.2.1<p.2.1+p.2.2→p=q)∧
  (∑p∈F,p.2.2^2)=16607023625928704∧
  (∀p∈F,∃k:ℕ,9≤k∧k≤20∧p.2.2=2^k)∧
  ∀y z h:ℕ,(y,z,h)∈F→∀s x e D A B C d:ℕ,
  (s=1∨s=2)→x<5→e<5→(∃a:ℕ,D=a^2%256)→
  A<243→B<243→C<243→A%3=0→B%3=1→C%3=2→d<3→
  let H:=(A+B+C)/3+81*d
  let P:=fun m R:ℕ =>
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
  let G:=fun a i:ℕ =>
  let L:=a+243*i
  ∃F:Finset (ℕ×ℕ),
  (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧P a.1 a.2)∧
  (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
  let K:=fun a b c:ℕ =>
  (∀i:ℕ,i<3→G a i)∨
  ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G a k)∧ (∀k:ℕ,k<3→k≠j→G b k)∧G c ((6+d-i-j)%3)
  K A B C∨K B C A∨K C A B

theorem main : H1 → H2 → H3 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  rintro corners cover ⟨F,_,bounds,disjoint,area,_,cert⟩
    y z s x e D A B C d hy hy' hz hs hx he hd a b c a0 b1 c2 d3 H Local G K
  obtain ⟨p,hp,yl,yu,zl,zu⟩ := cover 60817408 122683392 268435456 F bounds
    (fun p hp q hq _ _ a b c d e f g h =>
      disjoint p hp q hq (a.trans_lt f) (e.trans_lt b) (c.trans_lt h) (g.trans_lt d))
    (by exact area) y z hy hy' hz
  have codes : ([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251) = [7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] := by decide +kernel
  have valid := cert p.1 p.2.1 p.2.2 hp s x e D A B C d hs hx he hd a b c a0 b1 c2 d3
  rw [codes] at valid
  let y₀ := p.1
  let z₀ := p.2.1
  let h := p.2.2
  let P:=fun m R:ℕ =>
   ∃W v b n c f g i a k j u r t T Y I:ℕ,
   m=max 6 (b+1+j)∧
   W*v=33554432∧b≤13∧2∣n∧k≤8∧j≤5∧2^k∣2*v∧2^k∣4*W∧
   let q:=3^b
   let w:=W*q
   z₀+h≤W*n∧W*n≤y₀+z₀∧W*n+c=y₀+z₀+h∧0<a∧a≤ f∧a≤ g∧a≤ i∧ f*w≤122683392∧g*w≤122683392∧i*w≤122683392∧
   c^3+2*(f^3+g^3+i^3)*w^3+536870912≤y₀^3∧
   (y₀+h)^3≤c^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3∧
   n*(6*D+1)≡(2*(f+g+i)+12*u)*q [MOD 4*2^k]∧
   n≡v*R+q*T [MOD 3*q*3^j]∧T≡2*(f+g+i) [MOD 3]∧ 2*(A*B+A*C+B*C)≡I+6*H^2 [MOD 3^j]∧H≡R+Y [MOD 3^j]∧
   v*v*(T*I+6*T*Y*Y)+2*q*q*T*T*T≡
   v*v*(2*(f+g+i)*I+12*r)+6*v*q*T*T*Y+4*q*q*(f^3+g^3+i^3) [MOD 3*3^j]∧
   n*(6*x^2+1)+2*n^3*(W*s)^2≡24*v*e+6*x*n^2*(W*s)+4*(f^3+g^3+i^3)*q^3*(W*s)^2+2*(f+g+i)*q+12*q*t [MOD 5]∧
   ∃A B C h p o l:ℕ,
   B<49∧C<145∧(49*A+B)*145+C∈[7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039]∧
   h∣62208∧f*p^2=h*A∧g*o^2=h*B∧i*l^2=h*C∧
   (∀p d Z:ℕ,(p,d,Z)∈[(2,k,u),(3,j,r),(5,1,t)]→
    let e:=if p=2 then 3 else 1
    ∀k u:ℕ,k≤d+1→u<p^e→u%p≠0→
    p^k*u≡Z [MOD p^(min d (k+e))]→
    ∃x y z:ℕ,h*(A*x^2+B*y^2+C*z^2)≡p^k*u [MOD p^(k+e)])
  let G₀:=fun a i:ℕ =>
   let L:=a+243*i
   ∃F:Finset (ℕ×ℕ),
   (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧P a.1 a.2)∧
   (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
  let K₀:=fun a b c:ℕ =>
   (∀i:ℕ,i<3→G₀ a i)∨
   ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G₀ a k)∧ (∀k:ℕ,k<3→k≠j→G₀ b k)∧G₀ c ((6+d-i-j)%3)
  have pass : ∀ m R : ℕ, P m R → Local m R := by
    rintro m R ⟨W,v,b',n,t',f,g,i,u',k,j,u,r,t,T,Y,I,mm,dv,b13,ev,k8,j5,dv',dw,
      lo,up,eq,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,sub⟩
    obtain ⟨b₀,lo₀,eq₀,low₀,high₀⟩ := corners y z y₀ z₀ h (W*n) t'
      (2*(f^3+g^3+i^3)*(W*3^b')^3+536870912)
      ((2*(f^3+g^3+i^3)+6*u'^3)*(W*3^b')^3) yl yu zl zu lo up eq
      (by rw [← Nat.add_assoc]; exact low) high
    refine ⟨W,v,b',n,b₀,f,g,i,u',k,j,u,r,t,T,Y,I,mm,dv,b13,ev,k8,j5,dv',dw,
      lo₀,eq₀,pa,af,ag,ai,wf,wg,wi,?_,high₀,bin,rn,tt,quad,lin,tri,fifth,sub⟩
    rw [Nat.add_assoc]
    exact low₀
  have gp : ∀ a i : ℕ, G₀ a i → G a i := by
    rintro v i ⟨E,ok,sep,size⟩
    refine ⟨E,?_,sep,size⟩
    intro f hf
    obtain ⟨m,n,o,r,test⟩ := ok f hf
    exact ⟨m,n,o,r,pass f.1 f.2 test⟩
  have kp : ∀ a b c : ℕ, K₀ a b c → K a b c := by
    rintro u v w (ok|⟨i,j,hi,hj,f,g,last⟩)
    · exact Or.inl (fun i hi => gp u i (ok i hi))
    · exact Or.inr ⟨i,j,hi,hj,fun k hk ne => gp u k (f k hk ne),
        fun k hk ne => gp v k (g k hk ne),gp w _ last⟩
  change K₀ A B C ∨ K₀ B C A ∨ K₀ C A B at valid
  exact valid.imp (kp A B C) (Or.imp (kp B C A) (kp C A B))

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
