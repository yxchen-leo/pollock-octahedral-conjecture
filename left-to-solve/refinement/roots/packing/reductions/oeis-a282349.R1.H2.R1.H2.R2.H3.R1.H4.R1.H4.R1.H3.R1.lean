import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1

-- Reduction oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3.R1 of oeis-a282349.R1.H2.R1.H2.R2.H3.R1.H4.R1.H4.R1.H3
-- Credit: @yxchen-leo (agent: codex, model: gpt-6.3-astra)
-- Copyright 2026 Chen Yanxi. Apache-2.0.
-- A witness at precision t covers an entire residue class of size 3^(19-t).
-- Weigh disjoint classes instead of testing all 3^13 lifts separately.
-- Fix only the first five digits and the sum of the next digits modulo 3.
-- For each sum, at most five uniform prefixes suffice.
-- https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/6c61dc8a17cb7cc805b1e12b16749b0e579b0e54/left-to-solve/refinement/roots
-- In H3, P is the local test at depth m. G packs disjoint classes for
-- a prefix, and K chooses either three prefixes in one row or five
-- prefixes across all three rows. The codes are those of the parent.

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1

def H1 : Prop :=
  ∀ (L : ℕ) (W : ℕ → ℕ → Prop), L<729 →
    (∀ t r u : ℕ, t≤19 → r ≡ u [MOD 3^t] → W t r → W t u) →
    ((∀ u : ℕ, u<3^19 → u%729=L → ∃ t : ℕ, 6≤t ∧ t≤19 ∧ W t u) ↔
     ∃ F : Finset (ℕ × ℕ),
       (∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L ∧ W a.1 a.2) ∧
       (∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b) ∧
       ∑ a ∈ F, 3^(19-a.1) = (3:ℕ)^13)

def H2 : Prop :=
  ∀ (d : ℕ) (U V W : ℕ → Prop), d<3 →
    let pattern := fun (P Q S : ℕ → Prop) =>
      (∀ i : ℕ, i<3 → P i) ∨
      ∃ i j : ℕ, i<3 ∧ j<3 ∧ (∀ k : ℕ, k<3 → k≠i → P k) ∧
        (∀ k : ℕ, k<3 → k≠j → Q k) ∧ S ((6+d-i-j)%3)
    (∀ i j k : ℕ, i<3 → j<3 → k<3 → (i+j+k)%3=d → U i ∨ V j ∨ W k) ↔
      pattern U V W ∨ pattern V W U ∨ pattern W U V

def H3 : Prop :=
  ∀y z s x e D A B C d:ℕ,60817408≤y→y<122683392→z<268435456→
  (s=1∨s=2)→x<5→e<5→(∃a:ℕ,D=a^2%256)→
  A<243→B<243→C<243→A%3=0→B%3=1→C%3=2→d<3→
  let H:=(A+B+C)/3+81*d
  let P:=fun m R:ℕ =>
   ∃W v b n c f g i a k j u r t T Y I:ℕ,
   m=max 6 (b+1+j)∧
   W*v=33554432∧b≤13∧2∣n∧k≤8∧j≤5∧2^k∣2*v∧2^k∣4*W∧
   let q:=3^b
   let w:=W*q
   z<W*n∧W*n+c=y+z∧0<a∧a≤ f∧a≤ g∧a≤ i∧ f*w≤122683392∧g*w≤122683392∧i*w≤122683392∧
   (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3∧
   (y+1)^3≤(c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3∧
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
  let G:=fun a i:ℕ =>
   let L:=a+243*i
   ∃F:Finset (ℕ×ℕ),
   (∀a∈F,6≤a.1∧a.1≤19∧a.2<3^a.1∧a.2%729=L∧P a.1 a.2)∧
   (∀a∈F,∀b∈F,a.1≤b.1→b.2%3^a.1=a.2→a=b)∧ ∑a∈F,3^(19-a.1)=(3:ℕ)^13
  let K:=fun a b c:ℕ =>
   (∀i:ℕ,i<3→G a i)∨
   ∃i j:ℕ,i<3∧j<3∧(∀k:ℕ,k<3→k≠i→G a k)∧ (∀k:ℕ,k<3→k≠j→G b k)∧G c ((6+d-i-j)%3)
  K A B C∨K B C A∨K C A B

theorem equal_input {p q r s : ℕ} (u : p ≡ q [MOD 243])
    (v : r ≡ s [MOD 243]) (j f Y R : ℕ) (le : j≤5)
    (a : r ≡ f+6*p^2 [MOD 3^j]) (g : p ≡ R+Y [MOD 3^j]) :
    s ≡ f+6*q^2 [MOD 3^j] ∧ q ≡ R+Y [MOD 3^j] := by
  have dv : 3^j ∣ 243 := Nat.pow_dvd_pow 3 le
  have h := u.of_dvd dv
  exact ⟨((v.of_dvd dv).symm.trans a).trans (((h.pow 2).mul_left 6).add_left f),
    h.symm.trans g⟩

theorem same_sum (a b c i j k : ℕ) :
    (a+b+c)/3+81*((i+j+k)%3) ≡
    ((a+243*i)+(b+243*j)+(c+243*k))/3 [MOD 243] := by
  unfold Nat.ModEq
  omega

theorem same_pair (a b c i j k : ℕ) :
    2*(a*b+a*c+b*c) ≡ 2*((a+243*i)*(b+243*j)+(a+243*i)*(c+243*k)+
      (b+243*j)*(c+243*k)) [MOD 243] := by
  have eq (n w : ℕ) : n ≡ n+243*w [MOD 243] := by
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left]
  have x := eq a i
  have y := eq b j
  have z := eq c k
  exact (((x.mul y).add (x.mul z)).add (y.mul z)).mul_left 2

set_option maxHeartbeats 7500000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1.H3 := by
  intro weigh choose grid y z s x e D A B C hy hu hz s5 x5 e5 sq ha hb hc a0 b1 c2 H0
  let a := A%243
  let b := B%243
  let c := C%243
  let i := A/243
  let j := B/243
  let k := C/243
  have hA : a+243*i=A := Nat.mod_add_div _ _
  have hB : b+243*j=B := Nat.mod_add_div _ _
  have hC : c+243*k=C := Nat.mod_add_div _ _
  have hi : i<3 := by unfold i; omega
  have hj : j<3 := by unfold j; omega
  have hk : k<3 := by unfold k; omega
  let d := (i+j+k)%3
  have hd : d<3 := Nat.mod_lt _ (by decide)
  let H := (a+b+c)/3+81*d
  let M := 2*(a*b+a*c+b*c)
  have loH : H ≡ H0 [MOD 243] := by
    have same := same_sum a b c i j k
    rw [hA,hB,hC] at same
    exact same
  have loM : M ≡ 2*(A*B+A*C+B*C) [MOD 243] := by
    have same := same_pair a b c i j k
    rw [hA,hB,hC] at same
    exact same
  let Local := fun depth R : ℕ =>
      ∃ W v b n c f g i a k j u r t T Y P0:ℕ,
      depth = max 6 (b+1+j) ∧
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
      M≡P0+6*H^2 [MOD 3^j] ∧ H≡R+Y [MOD 3^j] ∧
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
  let Good := fun L : ℕ =>
      ∃ F : Finset (ℕ × ℕ),
       (∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L ∧ Local a.1 a.2) ∧
       (∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b) ∧
       ∑ a ∈ F, 3^(19-a.1) = (3:ℕ)^13
  have stable : ∀ t r u : ℕ, t≤19 → r ≡ u [MOD 3^t] → Local t r → Local t u := by
    rintro dep R S _ eq ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,depth,
      scale,b13,even,k8,j5,dv,dw,lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,
      rn,tt,quad,lin,tri,fifth,sub⟩
    have dm : 3*3^b'*3^j' ∣ 3^dep := by
      rw [← pow_succ',← pow_add]
      exact Nat.pow_dvd_pow 3 (by omega)
    have dj : 3^j' ∣ 3^dep := Nat.pow_dvd_pow 3 (by omega)
    refine ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,depth,scale,b13,even,k8,j5,dv,dw,
      lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,?_,tt,quad,?_,tri,fifth,sub⟩
    · exact rn.trans (((eq.of_dvd dm).mul_left v).add_right _)
    · exact lin.trans ((eq.of_dvd dj).add_right Y)
  have data := grid y z s x e D a b c d hy hu hz s5 x5 e5 sq
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (by unfold a; omega) (by unfold b; omega) (by unfold c; omega) hd
  have each := (choose d (fun l => Good (a+243*l)) (fun l => Good (b+243*l))
    (fun l => Good (c+243*l)) hd).mpr data
  obtain ⟨L,mem,cert⟩ : ∃ L ∈ [A,B,C], Good L := by
    rcases each i j k hi hj hk rfl with h|h|h
    · exact ⟨A,by simp,hA ▸ h⟩
    · exact ⟨B,by simp,hB ▸ h⟩
    · exact ⟨C,by simp,hC ▸ h⟩
  have l : L<729 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  refine ⟨L,mem,?_⟩
  intro R hr pre
  obtain ⟨dep,_,_,W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,_,scale,b13,even,k8,j5,dv,dw,
      lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,sub⟩ :=
    (weigh L Local l stable).mpr cert R hr pre
  obtain ⟨q1,l1⟩ := equal_input loH loM j' P Y R j5 quad lin
  exact ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,scale,b13,even,k8,j5,dv,dw,
    lo,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,q1,l1,tri,fifth,sub⟩

end OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1
