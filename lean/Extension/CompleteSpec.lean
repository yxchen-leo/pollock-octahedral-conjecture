import PaperCover
import OctahedralSeries

/-! Propositions for type comparison in a separate environment. -/
set_option autoImplicit false
namespace Octahedral.Complete

open PowerSeries

def regularity : Prop := JonesPall
def local_global : Prop := H2
def finite_cover : Prop := ∀ {y z S X E : ℕ}, 60817408 ≤ y → y<122683392 →
    z<268435456 → 2 ∣ S → Nat.Coprime S 15 → Grid.PaperPoint y z S X E
def manuscript_cover : Prop := Paper.FiniteCover
def cover : Prop := H3
def large : Prop := ∀ n : ℕ, 2^80 ≤ n → Positive 7 n

def pollock_positive : Prop := ∀ n : ℕ, 251 ≤ n → Positive 7 n
def pollock : Prop := ∀ n : ℕ, ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)
def at_most_seven : Prop := ∀ n : ℕ, ∃ j ≤ 7, Positive j n
def a282349 : Prop := ∀ n : ℕ, 0 < coeff n (Series.series^7)
def a131280 : Prop := ∀ n : ℕ, ∃ x : Fin 7 → ℕ, ∑ i, x i * (2*x i^2+1) / 3 = n
def positive_exceptions : Prop :=
    exceptions.card = 85 ∧ ∀ n : ℕ, 0 < n → (n ∈ exceptions ↔ ¬Positive 7 n)
def optimal_count : Prop := ∀ k : ℕ,
    (∀ n : ℕ, ∃ t : Fin k → ℕ, n = ∑ i, octahedral (t i)) ↔ 7 ≤ k
def optimal_at_most : Prop := ∀ k : ℕ,
    (∀ n : ℕ, ∃ j ≤ k, Positive j n) ↔ 7 ≤ k
def optimal_threshold : Prop := ∀ N : ℕ,
    (∀ n : ℕ, N ≤ n → Positive 7 n) ↔ 251 ≤ N

def manuscript_main : Prop :=
    (∀ n : ℕ, ∃ x : Fin 7 → ℕ, n = ∑ i, octahedral (x i)) ∧
    (∀ n : ℕ, 251 ≤ n → Positive 7 n) ∧
    (∀ k : ℕ, (∀ n : ℕ, ∃ x : Fin k → ℕ, n = ∑ i, octahedral (x i)) ↔ 7 ≤ k) ∧
    (∀ N : ℕ, (∀ n : ℕ, N ≤ n → Positive 7 n) ↔ 251 ≤ N)

end Octahedral.Complete
