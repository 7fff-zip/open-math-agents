import Mathlib

/-!
# Trace of a randomly shuffled product of A's and B's lies between Tr((AB)^s) and Tr(A^s B^s)

Source: https://mathoverflow.net/questions/442482
Credit: @xor2k

The question (Yaroslav Bulatov, MathOverflow 442482, 11 March 2023). The text below was taken
from a locally stored catalogue copy of the question (the page itself was not fetched); the
posing sentences are fully visible in that copy:
  How can I estimate the following value where $A,B$ are $d\times d$ matrices and expectation
  is taken over all random permutations of the product?
  $$E_\text{shuffle}[\operatorname{Tr}\underbrace{AA\cdots A}_s \underbrace{BB\cdots B}_s]$$
  In my application $A$ is a positive definite diagonal matrix, $B$ is positive definite
  symmetric rank-1, $\|A+B\|<1$. ...
  The following appears to hold empirically, is it true?
  $$\operatorname{Tr}(ABABAB\ldots AB) \le E_\text{shuffle}[\operatorname{Tr}\underbrace{AA\cdots A}_s
  \underbrace{BB\cdots B}_s] \le \operatorname{Tr}AA\cdots AA BB\cdots BB$$

What is stated: the positive claim asked (both inequalities), under the application hypotheses.

Reading choices:
* Matrices are real d x d, indexed by Fin d.
* A positive definite diagonal: A = diagonal a with a i > 0 for all i.
* B positive definite symmetric rank-1: read as real positive semidefinite of rank one (a rank
  one matrix of size d > 1 cannot be positive definite), which is exactly B = b bᵀ (here
  vecMulVec b b) with b a nonzero vector.
* The norm hypothesis ||A+B|| < 1 is dropped: the claim is stated without it, so the stated
  claim is more general than the one asked (it implies the asked one).
* s is any natural number (for s = 0 all three quantities equal Tr 1 = d).
* E_shuffle: the uniform average over all (2s)! permutations σ of the 2s factor positions of
  the product A..A B..B (s copies each); position i of the permuted product carries the factor
  in position σ i of the original, i.e. A if σ i < s and B otherwise. (Averaging over the
  C(2s,s) distinct words gives the same value.)
* Tr(ABAB...AB) with s factors AB is Tr((AB)^s); Tr AA..AA BB..BB is Tr(A^s B^s).

Numeric check: 200 random cases (d at most 4, s at most 4, all (2s)! permutations enumerated),
no violation of either inequality.

Disclosure: no answers of the page were available to us (only the question text in the
catalogue copy); we do not know whether an answer on the page settles it.
-/

namespace OMA.S_mo_442482

open Matrix

/-- The trace of the product of the 2s factors of A..A B..B permuted by σ: factor number i of
the new product is A if σ i < s, and B otherwise. -/
noncomputable def shuffledTrace {d : ℕ} (s : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ)
    (σ : Equiv.Perm (Fin (2 * s))) : ℝ :=
  (List.ofFn fun i : Fin (2 * s) => if (σ i : ℕ) < s then A else B).prod.trace

/-- E_shuffle: the average of `shuffledTrace` over all (2s)! permutations. -/
noncomputable def shuffleMean {d : ℕ} (s : ℕ) (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2 * s)), shuffledTrace s A B σ) / (Nat.factorial (2 * s) : ℝ)

/-- For A positive diagonal and B = b bᵀ of rank one,
Tr((AB)^s) ≤ E_shuffle[Tr(shuffled A^s B^s)] ≤ Tr(A^s B^s). -/
theorem main : ∀ (d s : ℕ) (a b : Fin d → ℝ), (∀ i, 0 < a i) → b ≠ 0 →
    ((diagonal a * vecMulVec b b) ^ s).trace ≤ shuffleMean s (diagonal a) (vecMulVec b b) ∧
      shuffleMean s (diagonal a) (vecMulVec b b) ≤ (diagonal a ^ s * vecMulVec b b ^ s).trace := by
  sorry

end OMA.S_mo_442482
