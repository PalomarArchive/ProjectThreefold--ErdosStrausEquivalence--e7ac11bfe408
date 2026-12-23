# The Bloom–Elsholtz criterion for the Erdős–Straus conjecture, in Lean 4

A Lean 4 / Mathlib proof of Theorem 1 of

> T. F. Bloom and C. Elsholtz, *Egyptian fractions*, Nieuw Archief voor Wiskunde (5) 23 (2022), no. 4, 237–245 ([arXiv:2210.04496](https://arxiv.org/abs/2210.04496)).

The Erdős–Straus conjecture ([Erdős Problem #242](https://www.erdosproblems.com/242)) says that 4/n = 1/x + 1/y + 1/z has a solution in positive integers for every n ≥ 2. Bloom and Elsholtz show that it holds if and only if every prime p lies in at least one of these congruence classes:

1. p ≡ −a/c (mod 4acd − 1) for some a, c, d ≥ 1;
2. p ≡ −(4c²d + 1)/k (mod 4cd) for some c, d, k ≥ 1 with k ∣ 4c²d + 1.

In Lean the first family is written as `4 * a * c * d - 1 ∣ c * p + a` (c is invertible modulo 4acd − 1), and the second as `k ∣ 4 * c ^ 2 * d + 1 ∧ 4 * c * d ∣ p + (4 * c ^ 2 * d + 1) / k`.

## Files

- `Challenge.lean`: the three advertised statements (each with one `sorry`), with the families written out.
- `Solution.lean`: the same three declarations, proved.
- `ErdosStrausEquivalence/Basic.lean`: the proof development.
- `comparator.json`, `formalization.yaml`: metadata for the [Palomar](https://submit.palomar-registry.org/) registry.

## Main theorems

- `ErdosStrausEquivalence.prime_rep_iff_bloom_elsholtz`: for a prime p, 4/p = 1/x + 1/y + 1/z has a solution in positive integers if and only if p lies in one of the two families.
- `ErdosStrausEquivalence.erdos_straus_iff_bloom_elsholtz`: Theorem 1 of Bloom–Elsholtz, for positive x, y, z and all n ≥ 2.
- `ErdosStrausEquivalence.erdos_242_variants_bloom_elsholtz`: the same criterion for the Formal Conjectures statement [`Erdos242.erdos_242`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/242.lean), which asks for distinct denominators 1 ≤ x < y < z and all n > 2. This is the statement proposed there as `erdos_242.variants.bloom_elsholtz` ([google-deepmind/formal-conjectures#11430](https://github.com/google-deepmind/formal-conjectures/pull/11430)).

Comparator checks that each solution has exactly its Challenge statement and uses only Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## How the proof goes

- **Families give solutions.** If cp + a = b(4acd − 1), then 4/p = 1/(abd) + 1/(acdp) + 1/(bcdp). If km = 4c²d + 1 and p + m = 4acd, then with f = ak − c, 4/p = 1/(adf) + 1/(acd) + 1/(fcdp). These are the identities in the paper.
- **Solutions give families.** Clear denominators to 4xyz = p(yz + xz + xy) and split on which of x, y, z are multiples of p. All three is impossible, and so is none for odd p. Two (the paper's Type II) leads, after removing common factors with gcds, to the first family; one (Type I) leads to the second. p = 2 lies in the first family.
- **Distinct denominators.** For odd n, a repeated denominator r in 4/n = 2/r + 1/z must be even, so 2/r = 1/(r/2), and 1/b = 1/(b+1) + 1/(b(b+1)) spreads the result over three distinct denominators. Every n > 2 is a multiple of 4 or of an odd prime, and solutions scale from a divisor to its multiples.

## Sources, prior work and provenance

- Source: Bloom and Elsholtz (2022), Theorem 1 and its proof (the result formalized). They note that similar statements appear earlier in work of Mordell, Nakayama and Rosati.
- Background: Erdős Problem #242, https://www.erdosproblems.com/242; the Formal Conjectures statement of the problem.
- Companion entry: [ProjectThreefold/ErdosStrausMordell](https://github.com/ProjectThreefold/ErdosStrausMordell), Mordell's congruence result for the same problem.
- Prior formalizations: we are not aware of an earlier formalization of this criterion, but have not searched systematically, so novelty of the formalization is not claimed.
- Authorship and process: Leon DeNardo (Project Threefold). The Lean code and statements were drafted by an AI agent (Claude Opus 5.5, Anthropic) and built on GitHub Actions; see the `automation` and `review` sections of `formalization.yaml`. No external human review yet.
- Licence: Apache License 2.0.

## Building

Lean `v4.37.1` with Mathlib `v4.37.1`:

    lake exe cache get
    lake build

To submit this repository to the Palomar registry, use https://submit.palomar-registry.org/ with `comparator.json` as the Comparator configuration.
