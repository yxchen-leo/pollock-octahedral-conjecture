import LatticeTransfer

/-!
Transfer on specified residue classes. The same certificate works in two
directions. On the upward passage a global solution is transformed back
by a map whose denominator divides its three coordinates. On the downward
passage one first transforms a solution to each local problem and cancels
the common multiplier, before using regularity of the smaller form.
-/
set_option autoImplicit false

namespace Octahedral.Transfer

def Represented (f : Triple) (n : ℕ) := ∃ x y z : ℕ, n = val f x y z
def Local (f : Triple) (n : ℕ) :=
  ∀ m : ℕ, 0 < m → HasMod f.1 f.2.1 f.2.2 n m

theorem represented_local {f : Triple} {n : ℕ} (h : Represented f n) : Local f n := by
  obtain ⟨x,y,z,rfl⟩ := h
  exact fun _ _ => ⟨x,y,z,Nat.ModEq.refl _⟩

def covers (f g : Triple) (s : Step) : Bool :=
  decide (0 < s.k ∧ 0 < s.d ∧ 0 < s.m ∧ 0 < s.period ∧
    s.d ∣ s.period ∧ s.m ∣ s.period^2 ∧ s.m ∣ 2*s.period) &&
  isMap g f 1 s.k s.embed &&
  s.maps.all (isMap f g s.k (s.d^2)) &&
  grid s.period (fun x y z => !(s.mask.testBit (val g x y z % s.m)) ||
    s.maps.any (fun M => integral s.d M x y z))

def marked (s : Step) (n : ℕ) : Prop := s.mask.testBit (n%s.m) = true

structure TransferOn (f g : Triple) (s : Step) : Prop where
  kpos : 0 < s.k
  mpos : 0 < s.m
  up : ∀ n, Represented f n → Represented g (s.k*n)
  down : ∀ n, marked s n → Represented g n → ∃ t, n = s.k*t ∧ Represented f t

theorem transferOn_of_check {f g : Triple} {s : Step} (ok : covers f g s) :
    TransferOn f g s := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hk,hd,hm,hp,hdp,hm2,hm'⟩,embed⟩,maps⟩,cover⟩ := ok
  refine ⟨hk,hm,?_,?_⟩
  · rintro _ ⟨x,y,z,rfl⟩
    have he := isMap_sound embed x y z
    rw [one_mul] at he
    exact ⟨_,_,_,he.symm⟩
  · rintro n hn ⟨x,y,z,rfl⟩
    have rr := grid_at cover hp x y z
    have key := valPeriod g x y z hm2 hm'
    unfold Nat.ModEq at key
    unfold marked at hn
    simp only [key, hn, Bool.not_true, Bool.false_or, List.any_eq_true] at rr
    obtain ⟨M,hM,hint⟩ := rr
    have hp' (t : ℕ) := (Nat.mod_modEq t s.period).of_dvd hdp
    have H := integral_lift (hp' x) (hp' y) (hp' z) hint
    obtain ⟨a,b,c,h⟩ := unscale hd (List.all_eq_true.mp maps M hM) H
    exact ⟨_,h.symm,a,b,c,rfl⟩

theorem upLocal {f g : Triple} {s : Step} (ok : TransferOn f g s)
    {n : ℕ} (h : Local f n) : Local g (s.k*n) := by
  intro m hm
  obtain ⟨x,y,z,he⟩ := h m hm
  obtain ⟨a,b,c,h'⟩ := ok.up _ ⟨x,y,z,rfl⟩
  have q : s.k * val f x y z ≡ s.k*n [MOD m] := he.mul_left s.k
  rw [h'] at q
  exact ⟨a,b,c,q⟩

theorem downLocal {f g : Triple} {s : Step} (ok : TransferOn f g s)
    {n : ℕ} (hn : marked s n) (h : Local g n) :
    ∃ t, n = s.k*t ∧ Local f t := by
  have aux (r : ℕ) (hr : 0 < r) : ∃ u, Represented f u ∧
      s.k*u ≡ n [MOD s.k*r] := by
    obtain ⟨x,y,z,e⟩ := h (s.m*(s.k*r)) (Nat.mul_pos ok.mpos (Nat.mul_pos ok.kpos hr))
    have key : val g x y z % s.m = n % s.m := e.of_dvd (dvd_mul_right _ _)
    obtain ⟨u,hu,hrep⟩ := ok.down (val g x y z)
      (by unfold marked; rw [key]; exact hn) ⟨x,y,z,rfl⟩
    exact ⟨u,hrep,by rw [← hu]; exact e.of_dvd (dvd_mul_left _ _)⟩
  obtain ⟨a,_,he⟩ := aux 1 (by decide)
  have hkn := (he.dvd_iff (dvd_mul_right _ _)).mp (dvd_mul_right _ _)
  obtain ⟨t,ht⟩ := hkn
  refine ⟨t,ht,?_⟩
  intro m hm
  obtain ⟨u,⟨x,y,z,rfl⟩,he⟩ := aux m hm
  rw [ht] at he
  exact ⟨x,y,z,Nat.ModEq.mul_left_cancel' ok.kpos.ne' he⟩

theorem ascend {f g : Triple} (s : Step) (ok : covers f g s) (reg : Regular g)
    {n : ℕ} (localF : Local f n) (mark : marked s (s.k*n)) : Represented f n := by
  have step := transferOn_of_check ok
  obtain ⟨u,h,rep⟩ := step.down _ mark (reg _ (upLocal step localF))
  exact (Nat.eq_of_mul_eq_mul_left step.kpos h).symm ▸ rep

theorem descend {f g : Triple} (s : Step) (ok : covers f g s) (reg : Regular f)
    {n : ℕ} (localG : Local g n) (mark : marked s n) : Represented g n := by
  have step := transferOn_of_check ok
  obtain ⟨u,hu,loc⟩ := downLocal step mark localG
  rw [hu]
  exact step.up u (reg u loc)


structure Branch where
  up : Bool
  source : Triple
  step : Step

def Branch.check (f : Triple) (m : ℕ) (b : Branch) : Bool :=
  decide (b.step.m ∣ m) &&
  if b.up then covers f b.source b.step else covers b.source f b.step

def Branch.accept (b : Branch) (n : ℕ) : Bool :=
  b.step.mask.testBit ((if b.up then b.step.k*n else n) % b.step.m)

def Sources : List Branch → Prop
  | [] => True
  | b :: l => Regular b.source ∧ Sources l

theorem branch_sound {f : Triple} {m n : ℕ} (b : Branch)
    (ok : b.check f m) (src : Regular b.source)
    (h : b.accept (n%m)) (loc : Local f n) : Represented f n := by
  simp only [Branch.check, Bool.and_eq_true, decide_eq_true_eq] at ok
  have eq := (Nat.mod_modEq n m).of_dvd ok.1
  unfold Branch.accept at h
  by_cases hu : b.up = true
  · simp only [hu,if_true] at ok h
    have he := eq.mul_left b.step.k
    unfold Nat.ModEq at he
    rw [he] at h
    exact ascend b.step ok.2 src loc h
  · simp only [if_neg hu] at ok h
    unfold Nat.ModEq at eq
    rw [eq] at h
    exact descend b.step ok.2 src loc h

theorem run_branches {f : Triple} {m n : ℕ} (bs : List Branch)
    (ok : bs.all (Branch.check f m)) (src : Sources bs)
    (h : bs.any (fun b => b.accept (n%m))) (loc : Local f n) : Represented f n := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [List.any_cons,Bool.or_eq_true] at h
    rw [Sources] at src
    rcases h with h|h
    · exact branch_sound b ok.1 src.1 h loc
    · exact ih ok.2 src.2 h

/-- For entries with a common scaling divisor it is usually advantageous
to reduce the target when that divisor is present and increase the target
on the complementary classes. The last parameter selects the classes that
are delegated to this finite certificate. -/
def checkPlan (f : Triple) (m p : ℕ) (bs : List Branch) (take : ℕ → Bool) : Prop :=
  (0 < m ∧ 0 < p ∧ m ∣ p^2 ∧ m ∣ 2*p) ∧ bs.all (Branch.check f m) = true ∧
    grid p (fun x y z =>
      let r := val f x y z % m
      !(take r) || bs.any (fun b => b.accept r)) = true

theorem plan {f : Triple} (m p : ℕ) (bs : List Branch) (take : ℕ → Bool)
    (src : Sources bs) (ok : checkPlan f m p bs take)
    {n : ℕ} (h : Local f n) (inc : take (n%m)) : Represented f n := by
  obtain ⟨⟨hm,hp,hs,hd⟩,checks,gr⟩ := ok
  obtain ⟨x,y,z,e⟩ := h m hm
  have key := (valPeriod f x y z hs hd).trans e
  have r := grid_at gr hp x y z
  unfold Nat.ModEq at key
  simp only [key,inc,Bool.not_true,Bool.false_or] at r
  exact run_branches bs checks src r h

theorem all_plan {f : Triple} (m p : ℕ) (bs : List Branch)
    (src : Sources bs) (ok : checkPlan f m p bs (fun _ => true)) :
    Regular f := fun _ h => plan m p bs _ src ok h rfl

end Octahedral.Transfer
