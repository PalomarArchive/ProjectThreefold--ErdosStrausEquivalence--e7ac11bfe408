module

public import ErdosStrausEquivalence

public section

/-!
# Proved solution

The proof development is in `ErdosStrausEquivalence/Basic.lean`; see its module docstring for
the method. Comparator checks that each declaration below has exactly the statement of its
counterpart in `Challenge.lean` and uses only the permitted axioms.
-/

theorem ErdosStrausEquivalence.prime_rep_iff_bloom_elsholtz (p : ℕ) (hp : p.Prime) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) ↔
      (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
      (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
        4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) :=
  ErdosStrausEquivalence.hasRep_iff_inFamilies_explicit hp

theorem ErdosStrausEquivalence.erdos_straus_iff_bloom_elsholtz :
    (∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) :=
  ErdosStrausEquivalence.erdos_straus_iff_families_explicit

theorem ErdosStrausEquivalence.erdos_242_variants_bloom_elsholtz :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) :=
  ErdosStrausEquivalence.erdos_242_iff_families_explicit
