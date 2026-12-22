import GridExhaust
import CoverPeriod

/-!
From a family of checked tiles to the covering statement as used by
OctahedralLarge. No upper bound on S, X or E is needed here.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Octahedral.Grid
open Transfer


theorem tile_index {y z : ℕ} (hy : 60817408 ≤ y) (hy' : y<122683392) (hz : z<268435456) :
    ∃ i, i<15104 ∧ InSquare (tileY i) (tileZ i) 20 y z := by
  let i := (y/2^20-58)*256 + z/2^20
  have hi : i < 15104 := by unfold i; omega
  have ea : 58+i/256=y/2^20 := by unfold i; omega
  have eb : i%256=z/2^20 := by unfold i; omega
  refine ⟨i,hi,?_⟩
  change InSquare ((58+i/256) <<< 20) ((i%256) <<< 20) 20 y z
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,ea,eb]
  constructor <;> omega

theorem tile_point {i y z S X E : ℕ} (sq : InSquare (tileY i) (tileZ i) 20 y z)
    (hy : y<2^27) (hz : z<2^28)
    (h2 : S%2=0) (h3 : S%3≠0) (h5 : S%5≠0) (tile : Tile i) :
    PaperPoint y z S X E := by
  obtain ⟨l,h,a⟩ := tile
  obtain ⟨e,x,s,st⟩ := choose_fifth h5 X E
  apply all_checked_sound h2 h3 st h
  rcases exhaust_sound (l:=l.flatMap jobs) (seen:=0) (X:=X)
    hy hz (state5_lt st) (by decide : 20≤20) sq a with no|cov
  · simp at no
  · exact cov

theorem full_grid (tiles : Tiles 0 15104) {y z S X E : ℕ}
    (hy : 60817408 ≤ y) (hy' : y<122683392) (hz : z<268435456)
    (h2 : S%2=0) (h3 : S%3≠0) (h5 : S%5≠0) :
    PaperPoint y z S X E := by
  obtain ⟨i,hi,sq⟩ := tile_index hy hy' hz
  exact tile_point sq (by omega) hz h2 h3 h5 (tiles i (Nat.zero_le _) hi)

theorem paper_cover (tiles : Tiles 0 15104) {y z S X E : ℕ}
    (hy : 60817408 ≤ y) (hy' : y<122683392) (hz : z<268435456)
    (h2 : 2 ∣ S) (cp : Nat.Coprime S 15) :
    PaperPoint y z S X E := by
  have no {p : ℕ} (hp : 1<p) (hd : p ∣ 15) : S%p≠0 := by
    intro h
    have d := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) hd
    rw [cp.gcd_eq_one,Nat.dvd_one] at d
    omega
  exact full_grid tiles hy hy' hz (Nat.mod_eq_zero_of_dvd h2)
    (no (by decide) (by decide)) (no (by decide) (by decide))

theorem tiles_h3 (tiles : Tiles 0 15104) : H3 := by
  intro y z S X E hy hy' hz _ _ _ h2 h3 h5
  exact paper_point_implies_point (full_grid (X:=X) (E:=E) tiles hy hy' hz h2 h3 h5)

theorem tiles_remaining (tiles : Tiles 0 15104) : Cover.Remaining :=
  Cover.h3_iff.mp (tiles_h3 tiles)

end Octahedral.Grid
