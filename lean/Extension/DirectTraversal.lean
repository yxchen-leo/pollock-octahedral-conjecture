import DirectTrial
import GridArm

/-!
The direct (unpacked) traversal in Section 7, one state at a time.
A passed node either has a successful test for this state or a
passed subtree for each of its 27 children. Failure and timeouts
have no constructor. Splitting rectangles is external to this test.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Octahedral.Direct

inductive Tree (B : Rectangle) (s : State) : ℕ → ℕ → ℕ → ℕ → Prop where
  | hit {k l g h} : Removal B s k l g h → Tree B s k l g h
  | children {k l g h} : k < 18 →
      (∀ a b c : ℕ, a<3 → b<3 → c<3 →
        Tree B s (k+1) (l+3^k*a) (g+3^k*b) (h+3^k*c)) →
      Tree B s k l g h

theorem tree_sound {B : Rectangle} {k l g h L G H X E S y z : ℕ}
    (t : Tree B (state L G H) k l g h)
    (hy : Contains B y z X) (even : S%2=0)
    (coords : Coordinates S X E L G H) (pref : Prefix L G H k l g h) :
    Grid.PaperPoint y z S X E := by
  induction t with
  | hit r => exact removal_sound r hy even coords pref
  | @children k l g h _ _ ih =>
    obtain ⟨rL,rG,rH⟩ := pref
    obtain ⟨a,ha,ea⟩ := Grid.digit L (by positivity : 0 < 3^k)
    obtain ⟨b,hb,eb⟩ := Grid.digit G (by positivity : 0 < 3^k)
    obtain ⟨c,hc,ec⟩ := Grid.digit H (by positivity : 0 < 3^k)
    apply ih a b c ha hb hc
    unfold Prefix
    rw [pow_succ,ea,eb,ec,rL,rG,rH]
    exact ⟨rfl,rfl,rfl⟩

def Passes (B : Rectangle) : Prop :=
  ∀ s : State, s.L < 5 → s.G < 2 → s.H < 5 → Tree B s 0 0 0 0

theorem direct_sound {B : Rectangle} {X E S y z : ℕ}
    (pass : Passes B) (hy : Contains B y z X)
    (even : S%2=0) (h3 : S%3 ≠ 0) (h5 : S%5 ≠ 0) :
    Grid.PaperPoint y z S X E := by
  obtain ⟨L,G,H,c⟩ := coordinates h3 h5 X E
  have t := pass (state L G H) (Nat.mod_lt _ (by decide : 0<5)) c.atFive
    (Nat.mod_lt _ (by decide : 0<5))
  exact tree_sound t hy even c (by simp [Prefix, Nat.mod_one])

end Octahedral.Direct
