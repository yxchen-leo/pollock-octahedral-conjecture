import GridSound
import SquareBudget

/-!
A partition into disjoint squares with a bound on their number.
The squares are chosen before the modular inputs. A previously covered
state may use the same checked job in any descendant square.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Octahedral.Grid.Squares

abbrev Cell := ℕ × ℕ × ℕ

def Within (p : Cell) (y z : ℕ) : Prop :=
  p.1 ≤ y ∧ y < p.1+p.2.2 ∧ p.2.1 ≤ z ∧ z < p.2.1+p.2.2

def Extent (Y Z w h y z : ℕ) : Prop := Y ≤ y ∧ y < Y+w ∧ Z ≤ z ∧ z < Z+h

def Served (D : ℕ → ℕ → Prop) (X n : ℕ) : Prop :=
  ∃ (q : Slice) (t : ℕ), Checked q ∧ t ∈ jobs q ∧ CompatibleA t X ∧
    (requested t).testBit n = true ∧ ∀ y z, D y z → Inside t y z

def Common (p : Cell) : Prop :=
  (∃ k : ℕ, 9 ≤ k ∧ k ≤ 20 ∧ p.2.2 = 2^k) ∧
    ∀ X n : ℕ, n < 50 → Served (Within p) X n

theorem Common.side_pos {p : Cell} (hp : Common p) : 0 < p.2.2 := by
  obtain ⟨k,_,_,e⟩ := hp.1
  rw [e]
  exact pow_pos (by decide) _

def Separate (F : Finset Cell) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, ∀ y z, Within p y z → Within q y z → p=q

def Partition (D : ℕ → ℕ → Prop) (n area : ℕ) : Prop :=
  ∃ F : Finset Cell, F.card ≤ n ∧ (∑ p ∈ F, p.2.2^2) = area ∧ Separate F ∧
    ∀ p ∈ F, Common p ∧ ∀ y z, Within p y z → D y z

theorem Partition.weaken {D E : ℕ → ℕ → Prop} {n a : ℕ}
    (h : Partition D n a) (grow : ∀ y z, D y z → E y z) : Partition E n a := by
  obtain ⟨F,size,area,sep,incl⟩ := h
  exact ⟨F,size,area,sep,fun p hp => ⟨(incl p hp).1,
    fun y z h => grow y z ((incl p hp).2 y z h)⟩⟩

theorem combine {D E R : ℕ → ℕ → Prop} {n a m b : ℕ}
    (f : Partition D n a) (g : Partition E m b)
    (left : ∀ y z, D y z → R y z) (right : ∀ y z, E y z → R y z)
    (disj : ∀ y z, D y z → E y z → False) : Partition R (n+m) (a+b) := by
  obtain ⟨F,nF,aF,sepF,inF⟩ := f
  obtain ⟨G,nG,aG,sepG,inG⟩ := g
  have dn : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hs := (inF p hp).1.side_pos
    have here : Within p p.1 p.2.1 := ⟨le_rfl,by omega,le_rfl,by omega⟩
    exact disj _ _ ((inF p hp).2 _ _ here) ((inG p hq).2 _ _ here)
  refine ⟨F ∪ G,?_,?_,?_,?_⟩
  · rw [Finset.card_union_of_disjoint dn]
    exact Nat.add_le_add nF nG
  · rw [Finset.sum_union dn,aF,aG]
  · intro p hp q hq y z u v
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact sepF _ hp _ hq _ _ u v
    · exact (disj y z ((inF p hp).2 y z u) ((inG q hq).2 y z v)).elim
    · exact (disj y z ((inF q hq).2 y z v) ((inG p hp).2 y z u)).elim
    · exact sepG _ hp _ hq _ _ u v
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact ⟨(inF p hp).1,fun y z t => left y z ((inF p hp).2 y z t)⟩
    · exact ⟨(inG p hp).1,fun y z t => right y z ((inG p hp).2 y z t)⟩

theorem vertical {Y Z w a b n m : ℕ}
    (p : Partition (Extent Y Z w w) n a)
    (q : Partition (Extent Y (Z+w) w w) m b) :
    Partition (Extent Y Z w (w+w)) (n+m) (a+b) := by
  apply combine p q <;> unfold Extent <;> intros <;> omega

theorem quadrants {Y Z k n₁ n₂ n₃ n₄ : ℕ}
    (ll : Partition (Extent Y Z (2^k) (2^k)) n₁ ((2^k)^2))
    (lu : Partition (Extent Y (Z+2^k) (2^k) (2^k)) n₂ ((2^k)^2))
    (rl : Partition (Extent (Y+2^k) Z (2^k) (2^k)) n₃ ((2^k)^2))
    (ru : Partition (Extent (Y+2^k) (Z+2^k) (2^k) (2^k)) n₄ ((2^k)^2)) :
    Partition (Extent Y Z (2^(k+1)) (2^(k+1))) (n₁+n₂+(n₃+n₄)) ((2^(k+1))^2) := by
  rw [show (2^(k+1))^2 = (2^k)^2+(2^k)^2+((2^k)^2+(2^k)^2) from by ring, pow_succ]
  apply combine (vertical ll lu) (vertical rl ru) <;> unfold Extent <;> intros <;> omega

def Earned (D : ℕ → ℕ → Prop) (mask : ℕ) : Prop :=
  ∀ X n : ℕ, n < 50 → mask.testBit (query X n) = true → Served D X n

theorem Earned.shrink {D E : ℕ → ℕ → Prop} {mask : ℕ}
    (h : Earned D mask) (incl : ∀ y z, E y z → D y z) : Earned E mask := by
  intro X n hn onbit
  obtain ⟨q,t,hq,mem,der,need,inside⟩ := h X n hn onbit
  exact ⟨q,t,hq,mem,der,need,fun y z hi => inside y z (incl y z hi)⟩

theorem add_states {l : List Slice} {Y Z k seen : ℕ} (ok : AllChecked l)
    (by₀ : Y + 2^k ≤ 2^27) (bz₀ : Z + 2^k ≤ 2^28) (hk : k ≤ 20)
    (inc : Earned (Extent Y Z (2^k) (2^k)) seen) :
    Earned (Extent Y Z (2^k) (2^k))
      (Nat.lor seen (collect (l.flatMap jobs) (address Y Z k))) := by
  intro X n hn onbit
  rcases hit_or onbit with old|fresh
  · exact inc X n hn old
  obtain ⟨t,mem,addr,state⟩ := collect_hit fresh
  obtain ⟨q,hq,hmem⟩ := List.mem_flatMap.mp mem
  obtain ⟨der,test⟩ := states_sound hn state
  refine ⟨q,t,in_checked ok hq,hmem,der,test,?_⟩
  rintro y z ⟨h₁,h₂,h₃,h₄⟩
  exact addr_hit (h₂.trans_le by₀) (h₄.trans_le bz₀) hk ⟨h₁,h₂,h₃,h₄⟩ addr

theorem finish_square {Y Z k now : ℕ}
    (lo : 9 ≤ k) (hi : k ≤ 20)
    (haveStates : Earned (Extent Y Z (2^k) (2^k)) now)
    (done : Nat.beq (Nat.land now target) target = true) :
    Partition (Extent Y Z (2^k) (2^k)) 1 ((2^k)^2) := by
  let p : Cell := (Y,Z,2^k)
  refine ⟨{p}, by simp, by simp [p], ?_, ?_⟩
  · intro a ha b hb _ _ _ _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · intro a ha
    have eq := Finset.mem_singleton.mp ha
    subst a
    exact ⟨⟨⟨k,lo,hi,rfl⟩,fun X n hn =>
      haveStates X n hn (included_bit done (target_hit hn))⟩,fun _ _ h => h⟩

theorem leaves_step (js : List ℕ) (r Y Z k seen : ℕ) :
    leaves js (r+1) Y Z (k+1) seen =
      let now := Nat.lor seen (collect js (address Y Z (k+1)))
      bif Nat.beq (Nat.land now target) target then 1 else
        (leaves js r Y Z k now + leaves js r Y (Z+2^k) k now) +
        (leaves js r (Y+2^k) Z k now + leaves js r (Y+2^k) (Z+2^k) k now) := by
  rw [← one_shift k]
  rfl

theorem descend {l : List Slice} (ok : AllChecked l) (r : ℕ) {Y Z k seen : ℕ}
    (yb : Y + 2^k ≤ 2^27) (zb : Z + 2^k ≤ 2^28)
    (depth : r+8 ≤ k) (hi : k ≤ 20)
    (inc : Earned (Extent Y Z (2^k) (2^k)) seen)
    (cap : leaves (l.flatMap jobs) r Y Z k seen ≤ 230957) :
    Partition (Extent Y Z (2^k) (2^k))
      (leaves (l.flatMap jobs) r Y Z k seen) ((2^k)^2) := by
  induction r generalizing Y Z k seen with
  | zero =>
    change 230958 ≤ 230957 at cap
    omega
  | succ r ih =>
    cases k with
    | zero => omega
    | succ k =>
      have update := add_states ok yb zb hi inc
      let now := Nat.lor seen (collect (l.flatMap jobs) (address Y Z (k+1)))
      rw [leaves_step] at cap ⊢
      dsimp only at cap ⊢
      have hk : r+8 ≤ k := by omega
      have hk' : k ≤ 20 := by omega
      cases test : Nat.beq (Nat.land now target) target with
      | true =>
        unfold now at test
        exact finish_square (by omega) hi update test
      | false =>
        unfold now at test
        rw [test] at cap
        change leaves (l.flatMap jobs) r Y Z k now +
          leaves (l.flatMap jobs) r Y (Z+2^k) k now +
          (leaves (l.flatMap jobs) r (Y+2^k) Z k now +
           leaves (l.flatMap jobs) r (Y+2^k) (Z+2^k) k now) ≤ 230957 at cap
        unfold now at cap
        rw [pow_succ] at yb zb update
        apply quadrants
        · exact ih (by omega) (by omega) hk hk'
            (update.shrink (by unfold Extent; intros; omega)) (by omega)
        · exact ih (by omega) (by omega) hk hk'
            (update.shrink (by unfold Extent; intros; omega)) (by omega)
        · exact ih (by omega) (by omega) hk hk'
            (update.shrink (by unfold Extent; intros; omega)) (by omega)
        · exact ih (by omega) (by omega) hk hk'
            (update.shrink (by unfold Extent; intros; omega)) (by omega)

def Window (a b y z : ℕ) : Prop :=
  60817408 ≤ y ∧ y < 122683392 ∧ z < 268435456 ∧
    a ≤ (y/1048576-58)*256+z/1048576 ∧ (y/1048576-58)*256+z/1048576 < b

theorem tile_window {i : ℕ} (hi : i < 15104) :
    tileY i + 2^20 ≤ 2^27 ∧ tileZ i + 2^20 ≤ 2^28 ∧
    ∀ y z, Extent (tileY i) (tileZ i) (2^20) (2^20) y z → Window i (i+1) y z := by
  change ((58+i/256) <<< 20) + 2^20 ≤ 2^27 ∧
    ((i%256) <<< 20) + 2^20 ≤ 2^28 ∧ ∀ y z,
      Extent ((58+i/256) <<< 20) ((i%256) <<< 20) (2^20) (2^20) y z → Window i (i+1) y z
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
  refine ⟨by omega,by omega,?_⟩
  rintro y z ⟨u,v,w,t⟩
  unfold Window
  omega

theorem budget_partition {a b n : ℕ} (h : Budget a b n) (hb : b ≤ 15104)
    (hn : n ≤ 230957) : a ≤ b ∧ Partition (Window a b) n ((b-a)*1099511627776) := by
  induction h with
  | @single i n h =>
    obtain ⟨l,state,le⟩ := h
    obtain ⟨yb,zb,inside⟩ := tile_window (show i < 15104 by omega)
    have fk : fuel i + 8 ≤ 20 := by unfold fuel; cases Nat.beq i 5770 <;> decide
    have zero : Earned (Extent (tileY i) (tileZ i) (2^20) (2^20)) 0 := by
      intro X m hm hit
      simp at hit
    obtain ⟨F,size,sum,sep,valid⟩ :=
      (descend state (fuel i) yb zb fk (by decide) zero (le.trans hn)).weaken inside
    rw [show (i+1-i)*1099511627776 = ((2:ℕ)^20)^2 by omega]
    exact ⟨by omega,F,size.trans le,sum,sep,valid⟩
  | @join a b c n m _ _ l r =>
    obtain ⟨bc,r'⟩ := r hb (by omega)
    obtain ⟨ab,l'⟩ := l (by omega) (by omega)
    refine ⟨ab.trans bc,?_⟩
    rw [show (c-a)*1099511627776 =
      (b-a)*1099511627776 + (c-b)*1099511627776 by omega]
    apply combine l' r' <;> unfold Window <;> intros <;> omega

theorem partition_from_budget (h : Budget 0 15104 230957) :
    ∃ F : Finset Cell, F.card ≤ 230957 ∧
    (∀ p ∈ F, 60817408 ≤ p.1 ∧ p.1+p.2.2 ≤ 122683392 ∧ p.2.1+p.2.2 ≤ 268435456) ∧
    (∀ p ∈ F, ∀ q ∈ F,
      p.1 < q.1+q.2.2 → q.1 < p.1+p.2.2 →
      p.2.1 < q.2.1+q.2.2 → q.2.1 < p.2.1+p.2.2 → p=q) ∧
    (∑ p ∈ F, p.2.2^2) = 16607023625928704 ∧ ∀ p ∈ F, Common p := by
  obtain ⟨_,F,size,area,disj,incl⟩ := budget_partition h (by decide) (by decide)
  refine ⟨F,size,?_,?_,area,fun p hp => (incl p hp).1⟩
  · intro p hp
    have hs := (incl p hp).1.side_pos
    have h₁ := (incl p hp).2 p.1 p.2.1 ⟨le_rfl,by omega,le_rfl,by omega⟩
    have h₂ := (incl p hp).2 (p.1+p.2.2-1) (p.2.1+p.2.2-1)
      ⟨by omega,by omega,by omega,by omega⟩
    exact ⟨h₁.1, by have := h₂.2.1; omega, by have := h₂.2.2.1; omega⟩
  · intro p hp q hq a b c d
    have hs := (incl p hp).1.side_pos
    have ht := (incl q hq).1.side_pos
    apply disj p hp q hq (max p.1 q.1) (max p.2.1 q.2.1) <;> unfold Within <;> omega

end Octahedral.Grid.Squares
