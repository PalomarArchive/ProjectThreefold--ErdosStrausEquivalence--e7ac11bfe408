# The Bloom–Elsholtz criterion for the Erdős–Straus conjecture, in Lean 4

A Lean 4 / Mathlib proof of Theorem 1 of

> T. F. Bloom and C. Elsholtz, *Egyptian fractions*, Nieuw Archief voor Wiskunde 5/23 (2022), no. 4, 237–245 ([arXiv:2210.04496](https://arxiv.org/abs/2210.04496)).

The Erdős–Straus conjecture ([Erdős Problem #242](https://www.erdosproblems.com/242)) says that 4/n = 1/x + 1/y + 1/z has a solution in positive integers for every n ≥ 2. Bloom and Elsholtz show that it holds if and only if every prime p lies in at least one of these congruence classes:

1. p ≡ −a/c (mod 4acd − 1) for some a, c, d ≥ 1;
2. p ≡ −(4c²d + 1)/k (mod 4cd) for some c, d, k ≥ 1 with k ∣ 4c²d + 1.

In Lean the first family is written as `4 * a * c * d - 1 ∣ c * p + a` (c is invertible modulo 4acd − 1), and the second as `k ∣ 4 * c ^ 2 * d + 1 ∧ 4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k`.

## Main theorems

All in [`ErdosStrausEquivalence.lean`](ErdosStrausEquivalence.lean):

- `hasRep_iff_inFamilies`: for a prime p, 4/p = 1/x + 1/y + 1/z has a solution in positive integers if and only if p lies in one of the two families.
- `erdos_straus_iff_families`: Theorem 1 of Bloom–Elsholtz, for positive x, y, z and all n ≥ 2.
- `erdos_242_iff_families`: the same criterion for the Formal Conjectures statement [`Erdos242.erdos_242`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), which asks for distinct denominators 1 ≤ x < y < z and all n > 2.
- `erdos_242_variants_bloom_elsholtz`: the previous theorem with both families written out.

Each depends only on Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound` (`#print axioms` at the end of the file; see the Actions log).

## How the proof goes

- **Families give solutions.** If cp + a = b(4acd − 1), then 4/p = 1/(abd) + 1/(acdp) + 1/(bcdp). If km = 4c²d + 1 and p + m = 4acd, then with f = ak − c, 4/p = 1/(adf) + 1/(acd) + 1/(fcdp). These are the identities in the paper.
- **Solutions give families.** Clear denominators to 4xyz = p(yz + xz + xy) and split on which of x, y, z are multiples of p. All three is impossible, and so is none for odd p. Two (the paper's Type II) leads, after removing common factors with gcds, to the first family; one (Type I) leads to the second. p = 2 lies in the first family.
- **Distinct denominators.** For odd n, a repeated denominator r in 4/n = 2/r + 1/z must be even, so 2/r = 1/(r/2), and 1/b = 1/(b+1) + 1/(b(b+1)) spreads the result over three distinct denominators. Every n > 2 is a multiple of 4 or of an odd prime, and solutions scale from a divisor to its multiples.

## Building

Lean `v4.35.0-rc2` with Mathlib `v4.35.0-rc2`:

    lake exe cache get
    lake build

Leon DeNardo (Project Threefold), with an AI assistant (Claude).
