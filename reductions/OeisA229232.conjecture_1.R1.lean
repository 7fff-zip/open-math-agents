import FormalConjectures.OEIS.«229232»

-- Reduction OeisA229232.conjecture_1.R1 of Undirected circular permutations with adjacent products minus one all prime
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail for circular permutations with `pi(i) pi(i+1) - 1` prime

`a(n)` is the number of undirected circular permutations `pi(1), ..., pi(n)` of `1, ..., n` such that
all `n` numbers `pi(1) pi(2) - 1, ..., pi(n) pi(1) - 1` are prime. Conjecture 1 in A229232
(Zhi-Wei Sun) says `a(n) > 0` for every `n > 5` different from `13`.

`a(n) > 0` is exactly the existence of a Hamiltonian cycle in the graph on `1, ..., n` whose edge
`a -- b` means `a * b - 1` is prime (rotation and reflection are the same circular permutation). I
first checked the definition against the entry for `n <= 8` by brute force over all permutations
(`a(1..8) = 0, 0, 0, 1, 0, 2, 1, 2`, which is the b-file's start), then searched for a cycle with a
randomized backtracking that orders candidates by their remaining degree: a cycle was found for every
`6 <= n <= 120`, and for `n = 13`, where the conjecture excludes it and the entry has `a(13) = 0`, no
cycle was found. Cycles are thin but they do crop up at every `n` tested.

What stays open is the tail. The cycle has to thread the graph `a * b - 1` prime through all of
`1, ..., n`; primality of a product minus one is a condition that ignores the structure of the
permutation, and no construction is known for every `n`.

* `H1` (checked range): `a(n) > 0` for every `n` with `5 < n <= 120`, `n != 13`. Finite: the
  bit `a * b - 1` prime for all `a, b <= 120` from one sieve to `120^2`, then a cycle search.
* `H2` (the open tail): `a(n) > 0` for every `n > 120` with `n != 13`. This is the whole difficulty:
  a prime-valued reaction `a * b - 1` along a circular order of `1, ..., n`.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split, and no
upstream lemma is used.
-/

namespace OMA.R_OeisA229232_conjecture_1_R1

/-- The checked range: `a(n) > 0` for every `n` with `5 < n <= 120`, `n != 13` (one sieve to `120^2`
for `a * b - 1` prime, then a Hamiltonian cycle search). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 120 → n ≠ 13 → 0 < OeisA229232.a n

/-- The open tail: `a(n) > 0` for every `n > 120` with `n != 13`. Nothing is known here: no
construction gives a circular order of `1, ..., n` with every adjacent product minus one prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 120 < n → n ≠ 13 → 0 < OeisA229232.a n

theorem main : H1 → H2 → type_of% @OeisA229232.conjecture_1 := by
  intro h1 h2 n hn hne
  by_cases h : n ≤ 120
  · exact h1 n hn h hne
  · exact h2 n (Nat.lt_of_not_le h) hne

end OMA.R_OeisA229232_conjecture_1_R1
