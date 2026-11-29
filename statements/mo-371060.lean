import Mathlib

/-!
# Permutation matrix with respect to F_p automorphisms

Source: https://mathoverflow.net/questions/371060/permutation-matrix-with-respect-to-f-p-automorphisms
Credit: @xor2k

The question (MathOverflow 371060) reads:
  Let $p$ be an odd prime at least $5$. Let $a_1, \dots, a_{p-1}$ be positive integers such that
  $a_i=i+p\cdot b_i$ for some integer $b_i$ for each $i$.
  Let $\sigma_k$ be an automorphism on $\{1, 2, \dots, p-1 \}$ sending $i$ to $ik \pmod p$ and
  $\delta_k$ is the inverse of $\sigma_k$. (So, $\sigma_1$ is the identity.)
  Let $M$ be a square matrix of size $p-1$ whose $ij$-th entry is $a_{\delta_i(j)}$. (So, its
  first row is $(a_1, a_2, \dots, a_{p-1})$.) [...]
  Is M invertible if $b_i+b_{p-i}=b_j+b_{p-j}$ for some $i\neq j$?

What is stated: the answer YES to this question, for every prime p >= 5 and all integer
sequences a, b as above. (The answer is NO; the proof file is a disproof.) The motivating remark
of the post (all pair sums equal implies M singular) and the numerical examples are not stated.

Conventions and reading choices:
* The rows and columns of M are indexed by `Fin (p - 1)`; the index `i : Fin (p - 1)` stands for
  the residue `i + 1` in {1, ..., p-1}. Since sigma_i is multiplication by i, its inverse delta_i
  is multiplication by the inverse of i mod p, so delta_i(j) is the representative in
  {1, ..., p-1} of j * i^(-1) mod p, computed in `ZMod p` and taken back by `ZMod.val`.
  (Check: for p = 5 and a = (1, 2, 3, 9) this gives exactly the 4 x 4 matrix shown in the post.)
* a and b are functions on the natural numbers with integer values; only their values at
  1, ..., p-1 matter. The hypotheses are 0 < a_i and a_i = i + p * b_i for 1 <= i <= p-1.
* Invertible means invertible as a rational matrix (the post computes M^(-1) with rational
  entries), i.e. nonzero determinant of M over Q.
* The condition is transcribed literally: there are i, j in {1, ..., p-1} with i different from j
  and b_i + b_(p-i) = b_j + b_(p-j). Read literally, j = p - i always satisfies it. The context
  of the post (pair sums all equal forces singularity; the p = 5 example has b_1 + b_4 = 1 and
  b_2 + b_3 = 0) suggests the asker may have meant that not all pair sums are equal. The
  counterexample used in the proof file (p = 7, a = (8, 2, 3, 4, 5, 6), b = (1, 0, 0, 0, 0, 0))
  satisfies every one of these readings: b_2 + b_5 = b_3 + b_4 = 0 for two different pairs, and
  b_1 + b_6 = 1 differs from them.
-/

namespace OMA.S_mo_371060

/-- The matrix of the question: the entry in row `i` and column `j` (standing for the residues
`i + 1` and `j + 1`) is `a` at the representative of `(j + 1) * (i + 1)⁻¹` mod `p`. -/
def M (p : ℕ) (a : ℕ → ℤ) : Matrix (Fin (p - 1)) (Fin (p - 1)) ℚ :=
  fun i j => (a (((j.val + 1 : ℕ) : ZMod p) * ((i.val + 1 : ℕ) : ZMod p)⁻¹).val : ℚ)

/-- For a prime `p ≥ 5` and positive integers `a_i = i + p b_i` (`1 ≤ i ≤ p - 1`), if
`b_i + b_(p-i) = b_j + b_(p-j)` for some `i ≠ j`, then `M` is invertible. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ a b : ℕ → ℤ,
    (∀ i, 1 ≤ i → i ≤ p - 1 → 0 < a i ∧ a i = i + p * b i) →
    (∃ i j, 1 ≤ i ∧ i ≤ p - 1 ∧ 1 ≤ j ∧ j ≤ p - 1 ∧ i ≠ j ∧
      b i + b (p - i) = b j + b (p - j)) →
    (M p a).det ≠ 0 := by
  sorry

end OMA.S_mo_371060
