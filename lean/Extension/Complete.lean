import GridCertificate
import PaperCover
import PaperSums
import JonesPallProof
import ReducedResults

/-!
Final statements. GridCertificate is generated from the collection
of checked tile proofs. All dependencies on regularity and coverage
are discharged here. The archived Solution module remains unchanged.
-/
set_option autoImplicit false

namespace Octahedral.Complete

open PowerSeries

theorem regularity : JonesPall := Mordell.jonesPall

theorem local_global : H2 := Mordell.h2

theorem finite_cover {y z S X E : ℕ} (hy : 60817408 ≤ y) (hy' : y<122683392)
    (hz : z<268435456) (h2 : 2 ∣ S) (cp : Nat.Coprime S 15) :
    Grid.PaperPoint y z S X E :=
  Grid.paper_cover Grid.all_tiles hy hy' hz h2 cp

theorem manuscript_cover : Paper.FiniteCover := Paper.vector_cover Grid.all_tiles

theorem cover : H3 := Paper.cover_to_H3 manuscript_cover

theorem large (n : ℕ) (hn : 2^80 ≤ n) : Positive 7 n :=
  large_pos local_global cover n hn

theorem pollock_positive : ∀ n : ℕ, 251 ≤ n → Positive 7 n :=
  Octahedral.pollock_positive regularity cover

theorem pollock : ∀ n : ℕ, ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) :=
  Octahedral.pollock regularity cover

theorem at_most_seven (n : ℕ) : ∃ j ≤ 7, Positive j n :=
  (Paper.at_most_iff 7 n).mp (pollock n)

theorem a282349 : ∀ n : ℕ, 0 < coeff n (Series.series^7) :=
  fun n => (Series.support 7 n).mpr (pollock n)

theorem a131280 : ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2*x i^2+1) / 3 = n :=
  Series.oeis_iff.mp a282349

theorem positive_exceptions :
    exceptions.card = 85 ∧ ∀ n : ℕ, 0 < n → (n ∈ exceptions ↔ ¬Positive 7 n) :=
  Octahedral.positive_exceptions regularity cover

theorem optimal_count (k : ℕ) :
    (∀ n : ℕ, ∃ t : Fin k → ℕ, n = ∑ i, octahedral (t i)) ↔ 7 ≤ k :=
  Reduced.optimal_count Mordell.remaining (Cover.h3_iff.mp cover) k

theorem optimal_at_most (k : ℕ) :
    (∀ n : ℕ, ∃ j ≤ k, Positive j n) ↔ 7 ≤ k :=
  (forall_congr' (Paper.at_most_iff k)).symm.trans (optimal_count k)

theorem optimal_threshold (N : ℕ) :
    (∀ n : ℕ, N ≤ n → Positive 7 n) ↔ 251 ≤ N :=
  Reduced.optimal_threshold Mordell.remaining (Cover.h3_iff.mp cover) N

theorem manuscript_main :
    (∀ n : ℕ, ∃ x : Fin 7 → ℕ, n = ∑ i, octahedral (x i)) ∧
    (∀ n : ℕ, 251 ≤ n → Positive 7 n) ∧
    (∀ k : ℕ, (∀ n : ℕ, ∃ x : Fin k → ℕ, n = ∑ i, octahedral (x i)) ↔ 7 ≤ k) ∧
    (∀ N : ℕ, (∀ n : ℕ, N ≤ n → Positive 7 n) ↔ 251 ≤ N) :=
  ⟨pollock,pollock_positive,optimal_count,optimal_threshold⟩

end Octahedral.Complete
