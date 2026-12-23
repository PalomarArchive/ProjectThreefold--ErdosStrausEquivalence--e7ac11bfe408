module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section

/-!
# Advertised statements: the Bloom–Elsholtz criterion for Erdős–Straus

The Erdős–Straus conjecture (Erdős Problem 242) asserts that `4/n = 1/x + 1/y + 1/z` has a
solution in positive integers for every `n ≥ 2`. Theorem 1 of T. F. Bloom and C. Elsholtz,
*Egyptian fractions*, Nieuw Archief voor Wiskunde (5) 23 (2022), 237–245 (arXiv:2210.04496),
states that this holds if and only if every prime `p` lies in one of the congruence classes

* `p ≡ -a/c (mod 4acd - 1)` for some `a, c, d ≥ 1`, or
* `p ≡ -(4c²d + 1)/k (mod 4cd)` for some `c, d, k ≥ 1` with `k ∣ 4c²d + 1`.

Since `c` is invertible modulo `4acd - 1`, the first condition is written below as
`4 * a * c * d - 1 ∣ c * p + a`. In the second, `(4c²d + 1)/k` is an integer and the condition is
written as `4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k`. The subtraction and division in these
conditions are on natural numbers; they agree with the integer operations because `4acd ≥ 1`
and `k ∣ 4c²d + 1`. Division in the equations is in `ℚ`, with `n, x, y, z` cast from `ℕ`.
-/

/-- **Bloom–Elsholtz, the criterion at a single prime.** For a prime `p`, `4/p` is a sum of
three unit fractions with positive integer denominators exactly when `p` lies in one of the two
families. -/
theorem ErdosStrausEquivalence.prime_rep_iff_bloom_elsholtz (p : ℕ) (hp : p.Prime) :
    (∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ (4 : ℚ) / p = 1 / x + 1 / y + 1 / z) ↔
      (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
      (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
        4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) := by
  sorry

/-- **Bloom–Elsholtz, Theorem 1.** The Erdős–Straus conjecture (positive integer denominators,
every `n ≥ 2`) holds if and only if every prime lies in one of the two families. -/
theorem ErdosStrausEquivalence.erdos_straus_iff_bloom_elsholtz :
    (∀ n : ℕ, 2 ≤ n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      (4 : ℚ) / n = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) := by
  sorry

/-- **The Formal Conjectures form.** The same criterion for the statement of Erdős Problem 242
in the Formal Conjectures repository (`Erdos242.erdos_242`), which asks for distinct
denominators `1 ≤ x < y < z` and every `n > 2`. This is the statement proposed there as
`erdos_242.variants.bloom_elsholtz`. -/
theorem ErdosStrausEquivalence.erdos_242_variants_bloom_elsholtz :
    (∀ n : ℕ, 2 < n → ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z) ↔
      ∀ p : ℕ, p.Prime →
        (∃ a c d : ℕ, 0 < a ∧ 0 < c ∧ 0 < d ∧ 4 * a * c * d - 1 ∣ c * p + a) ∨
        (∃ c d k : ℕ, 0 < c ∧ 0 < d ∧ 0 < k ∧ k ∣ 4 * c ^ 2 * d + 1 ∧
          4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k) := by
  sorry
