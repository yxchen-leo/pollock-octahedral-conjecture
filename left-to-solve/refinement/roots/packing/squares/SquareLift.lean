import SquareGeometry
import SquarePrelude
import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-!
Update the three-root and packing arguments with a common square at
each leaf. This file does not import the old pointwise grid theorem.
-/
namespace PollockBlocks

open Octahedral Octahedral.Grid Octahedral.Grid.Squares Octahedral.Transfer

set_option maxHeartbeats 5000000

/-- A single word that works throughout a square satisfies the two
extremal tests with a common diagonal coordinate. -/
theorem endpoints {y z L J w : ℕ} {f : Triple} {a : ℕ} (hl : 0 < L)
    (data : ∀ i j, Within (y,z,L) i j → Region f a w J i j) :
    ∃ c : ℕ, z+L ≤ J ∧ J ≤ y+z ∧ J+c=y+z+L ∧
      0<a ∧ a≤f.1 ∧ a≤f.2.1 ∧ a≤f.2.2 ∧
      f.1*w≤122683392 ∧ f.2.1*w≤122683392 ∧ f.2.2*w≤122683392 ∧
      c^3 + 2*cubes f*w^3 + 536870912 ≤ y^3 ∧
      (y+L)^3 ≤ c^3 + (2*cubes f+6*a^3)*w^3 := by
  have yr : y < y+L := by omega
  have zr : z < z+L := by omega
  obtain ⟨u,v,h,k,fw,gw,iw,c,_,base,_,_⟩ := data y z ⟨le_rfl,yr,le_rfl,zr⟩
  obtain ⟨_,_,_,_,_,_,_,c₁,lo,x,l,_⟩ :=
    data y (z+L-1) ⟨le_rfl,yr,by dsimp; omega,by dsimp; omega⟩
  obtain ⟨_,_,_,_,_,_,_,c₂,_,x',_,h'⟩ :=
    data (y+L-1) z ⟨by dsimp; omega,by dsimp; omega,le_rfl,zr⟩
  rw [show c₂=c₁ by omega,show y+L-1+1=y+L by omega] at h'
  exact ⟨c₁+1,by omega,by omega,by omega,u,v,h,k,fw,gw,iw,l,h'⟩

def Prefix (y z len : ℕ) : Prop :=
  ∀ s x e D A0 B0 C0:ℕ,
    (s=1∨s=2) → x<5 → e<5 → (∃ a:ℕ,D=a^2%256) →
    A0<729 → B0<729 → C0<729 → A0%3=0 → B0%3=1 → C0%3=2 →
    let H:=(A0+B0+C0)/3
    ∃ L ∈ [A0,B0,C0], ∀ R:ℕ,R<3^19 → R%729=L →
    ∃ W v b n c f g i a k j u r t T Y P0:ℕ,
    W*v=33554432 ∧ b≤13 ∧ 2∣n ∧ k≤8 ∧ j≤5 ∧ 2^k∣2*v ∧ 2^k∣4*W ∧
    let q:=3^b
    let w:=W*q
    z+len≤W*n ∧ W*n≤y+z ∧ W*n+c=y+z+len ∧ 0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w≤122683392 ∧ g*w≤122683392 ∧ i*w≤122683392 ∧
    c^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3 ∧
    (y+len)^3≤c^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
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

theorem use_common {y z len : ℕ} (h : Common (y,z,len)) : Prefix y z len := by
  intro S X E D A B C h5' _ _ der _ _ _ a0 b1 c2 H
  have h5 : S%5 ≠ 0 := by omega
  refine PollockBranches.prefix_choice A B C ?_
  intro ar br cr _ _ _ ea eb ec
  obtain ⟨P,g,quad⟩ := PollockBranches.extend_three ea eb ec a0 b1 c2
  obtain ⟨a,rfl⟩ := der
  obtain ⟨e,x,s,st⟩ := choose_fifth h5 X E
  obtain ⟨q,key,⟨_,yes⟩,mem',deriv,need,inside⟩ :=
    h.2 a (state5 e x s) (state5_lt st)
  obtain ⟨slot,pos⟩ := List.mem_iff_getElem?.mp mem'
  have lt := (state5_lt st).trans (by decide : 50<96)
  have fit : Fits requested := fun j => (requested_lt j).trans (by decide)
  have bit : (roll (jobs q) requested).testBit (96*slot+state5 e x s) :=
    (roll_bit fit pos lt).trans need
  unfold assess at yes
  obtain ⟨wd,cap,K,root,Y,p,m,arm,ok,hit⟩ :=
    PollockBranches.select_high g (included_bit yes bit)
  have hl : 0 < len := h.side_pos
  have here : Within (y,z,len) y z := ⟨le_rfl,by dsimp; omega,le_rfl,by dsimp; omega⟩
  obtain ⟨adm,_,binary,five⟩ := allowed_sound (inside y z here) deriv pos lt hit
  have region : ∀ i j, Within (y,z,len) i j →
      Region (chosen wd).f (fmin (chosen wd).f) (scale wd) (shift wd) i j :=
    fun i j w => (allowed_sound (inside i j w) deriv pos lt hit).2.1
  have reg := endpoints hl region
  obtain ⟨d1,d2,pass2⟩ := PollockProfile.binary adm binary
  obtain ⟨t,ht,pass5⟩ := pass_five adm st five
  obtain ⟨R,memR,j,T,hj,mark,hn,ht',hp,hH,pass3⟩ :=
    PollockBranches.read_path arm adm ok
  have qrel := (quad.of_dvd (show 3^j ∣ 729 from Nat.pow_dvd_pow 3
    (show j≤6 by omega))).trans (hp.add_right (6*H^2))
  refine ⟨R,memR,?_⟩
  rw [shift,mul_comm (nj wd)] at reg
  obtain ⟨c,lo,up,eq,ap,lf,lg,li,wf,wg,wi',low,high⟩ := reg
  let f := (chosen wd).f
  refine ⟨wi wd,vi wd,bex wd,nj wd,c,f.1,f.2.1,f.2.2,fmin f,prec wd,j,binTarget wd,
    m,t,T,Y,p,scale_eq adm.dyadic,adm.triadic,adm.parity,adm.prec_le,hj,d1,d2,
    lo,up,eq,ap,lf,lg,li,wf,wg,wi',low,high,pass2,hn,ht',qrel,hH,pass3,pass5,?_⟩
  have accept : Accepts (chosen wd) (prec wd) j (binTarget wd) m t :=
    ⟨adm.mark,mark,ht⟩
  obtain ⟨sub,⟨inList,hdiv,ha,hb,hc⟩,two,three,five'⟩ :=
    PollockProfile.uniform_substitution hj adm.prec_le accept
  obtain ⟨bl,cl,inCodes⟩ :=
    PollockProfile.encode (a:=sub.g.1) (b:=sub.g.2.1) (c:=sub.g.2.2) inList
  refine ⟨sub.g.1,sub.g.2.1,sub.g.2.2,sub.h,sub.roots.1,sub.roots.2.1,sub.roots.2.2,
    bl,cl,inCodes,hdiv,ha,hb,hc,?_⟩
  intro prime d R pd
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at pd
  rcases pd with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact PollockReverse.get_digits (D:=8) Nat.prime_two 3 adm.prec_le two
  · exact PollockReverse.get_digits (D:=5) (by decide : Nat.Prime 3) 1 hj three
  · exact PollockReverse.get_digits (D:=1) (by decide : Nat.Prime 5) 1 (le_refl 1) five'



def Packed (y z len : ℕ) : Prop :=
  ∀s x e D A B C d:ℕ,
  (s=1∨s=2)→x<5→e<5→(∃a:ℕ,D=a^2%256)→
  A<243→B<243→C<243→A%3=0→B%3=1→C%3=2→d<3→
  let H:=(A+B+C)/3+81*d
  let P:=fun m R:ℕ =>
   ∃W v b n c f g i a k j u r t T Y I:ℕ,
   m=max 6 (b+1+j)∧
   W*v=33554432∧b≤13∧2∣n∧k≤8∧j≤5∧2^k∣2*v∧2^k∣4*W∧
   let q:=3^b
   let w:=W*q
   z+len≤W*n∧W*n≤y+z∧W*n+c=y+z+len∧0<a∧a≤ f∧a≤ g∧a≤ i∧ f*w≤122683392∧g*w≤122683392∧i*w≤122683392∧
   c^3+2*(f^3+g^3+i^3)*w^3+536870912≤y^3∧
   (y+len)^3≤c^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3∧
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

open OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1 in
set_option maxHeartbeats 7500000 in
theorem count_prefix {y z len : ℕ} (grid : Prefix y z len) :
    Packed y z len := by
  have weigh := PollockPacking.step1
  have choose := PollockPacking.step2
  intro s x e D a b c d s5 x5 e5 sq ha hb hc a0 b1 c2 hd H Local G K
  let Good := fun L : ℕ =>
      ∃ F : Finset (ℕ × ℕ),
       (∀ a ∈ F, 6≤a.1 ∧ a.1≤19 ∧ a.2<3^a.1 ∧ a.2%729=L ∧ Local a.1 a.2) ∧
       (∀ a ∈ F, ∀ b ∈ F, a.1≤b.1 → b.2%3^a.1=a.2 → a=b) ∧
       ∑ a ∈ F, 3^(19-a.1) = (3:ℕ)^13
  have stable : ∀ t r u : ℕ, t≤19 → r ≡ u [MOD 3^t] → Local t r → Local t u := by
    rintro dep R S _ eq ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,depth,
      scale,b13,even,k8,j5,dv,dw,lo,up,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,
      rn,tt,quad,lin,tri,fifth,sub⟩
    have dm : 3*3^b'*3^j' ∣ 3^dep := by
      rw [← pow_succ',← pow_add]
      exact Nat.pow_dvd_pow 3 (by omega)
    have dj : 3^j' ∣ 3^dep := Nat.pow_dvd_pow 3 (by omega)
    refine ⟨W,v,b',n,c',f,g,i',a',k',j',u,r,t,T,Y,P,depth,scale,b13,even,k8,j5,dv,dw,
      lo,up,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,?_,tt,quad,?_,tri,fifth,sub⟩
    · exact rn.trans (((eq.of_dvd dm).mul_left v).add_right _)
    · exact lin.trans ((eq.of_dvd dj).add_right Y)
  apply (choose d (G a) (G b) (G c) hd).mp
  intro i j k hi hj hk sum
  let A := a+243*i
  let B := b+243*j
  let C := c+243*k
  have u : A<729 := by unfold A; omega
  have v : B<729 := by unfold B; omega
  have w : C<729 := by unfold C; omega
  obtain ⟨L,mem,all⟩ := grid s x e D A B C s5 x5 e5 sq u v w
    (by unfold A; omega) (by unfold B; omega) (by unfold C; omega)
  have opt : L=A ∨ L=B ∨ L=C := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using mem
  have l : L<729 := by omega
  have back : Good L := by
    apply (weigh L Local l stable).mp
    intro R hr pre
    obtain ⟨W,v',b',n,c',f,g,i',a',k',j',u',r,t,T,Y,P,scale,b13,even,k8,j5,dv,dw,
        lo,up,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,quad,lin,tri,fifth,sub⟩ :=
      all R hr pre
    have sm : H ≡ (A+B+C)/3 [MOD 243] := by
      have p := same_sum a b c i j k
      rw [sum] at p
      exact p
    have qd := same_pair a b c i j k
    obtain ⟨q1,l1⟩ := equal_input sm.symm qd.symm j' P Y R j5 quad lin
    exact ⟨max 6 (b'+1+j'), le_max_left _ _,by omega,
      W,v',b',n,c',f,g,i',a',k',j',u',r,t,T,Y,P,rfl,scale,b13,even,k8,j5,dv,dw,
      lo,up,ct,pa,af,ag,ai,wf,wg,wi,low,high,bin,rn,tt,q1,l1,tri,fifth,sub⟩
  rcases opt with h|h|h
  · left
    exact show Good A from (h ▸ back)
  · right; left
    exact show Good B from (h ▸ back)
  · right; right
    exact show Good C from (h ▸ back)

theorem disjoint_cells (budget : Budget 0 15104 230957) : OMA.R_oeis_a282349_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  obtain ⟨F,size,bounds,unique,area,all⟩ := partition_from_budget budget
  refine ⟨F,size,bounds,unique,area,fun c hc => (all c hc).1,?_⟩
  intro y z len hp
  have codes : ([1,1,1,1,1,2,1,3,4,8,123,1,1,1,1,2,2,6,16,116,1,2,3,1,2,6,12,6,113,2,2,4,4,8,12,114,3,2,15,15,111,3,7,2,6,274,8,8,8,8,24,90,3,12,151,272,584,8,24,1136,48,2368,1184,294,145,3,2,1,3,6,30,248,4,5,139,6,6659,4,141,8,24,552,4,12,24,24,248,888,3552,9175,299,16,21444,870].scanl Nat.add 7251) = [7251,7252,7253,7254,7255,7256,7258,7259,7262,7266,7274,7397,7398,7399,7400,7401,7403,7405,7411,7427,7543,7544,7546,7549,7550,7552,7558,7570,7576,7689,7691,7693,7697,7701,7709,7721,7835,7838,7840,7855,7870,7981,7984,7991,7993,7999,8273,8281,8289,8297,8305,8329,8419,8422,8434,8585,8857,9441,9449,9473,10609,10657,13025,14209,14503,14648,14651,14653,14654,14657,14663,14693,14941,14945,14950,15089,15095,21754,21758,21899,21907,21931,22483,22487,22499,22523,22547,22795,23683,27235,36410,36709,36725,58169,59039] := by decide +kernel
  rw [codes]
  exact count_prefix (use_common (all (y,z,len) hp))

end PollockBlocks
