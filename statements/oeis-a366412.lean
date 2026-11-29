import Mathlib

/-!
# A366412: Number of nontrivial solutions to the P^*_k problem in base n.

Source: https://oeis.org/A366412

Conjecture (from the comment section of the entry, Sayan Dutta, Oct 09 2023):
It has been conjectured that for a given composite base B, if there are no new nontrivial
solutions (except for extensions) in (2k + 1) digits, then there would be no new solutions in
(2k + 3) digits (see Saha et al. link).

Reference: S. Saha, S. Gupta, S. Dutta, S. Chatterjee, Characterising Solutions of Anomalous
Cancellation, arXiv:2302.00479 (2023), Section 4 (Discussion).

Definitions (from the entry and the paper). Fix a base B. A (2k+1)-digit number
N = [a_1 ... a_k b c_1 ... c_k] (all digits in 0..B-1, leading digit a_1 nonzero) with blocks
a = [a_1 ... a_k], b, c = [c_1 ... c_k] has property P_k if
[a_1 ... a_k] * [b c_1 ... c_k] = [a_1 ... a_k b] * [c_1 ... c_k], i.e. (the entry)
(a*B + b)*c = a*(b*B^k + c). It has property P^*_k (a nontrivial solution) if moreover no two
of a, b, c are 0 and not all digits are equal (a_i = b = c_i for all i). If N = [a b c] is a
solution with 2k+1 digits then N^+ = [a_1 ... a_k b b b c_1 ... c_k] is a solution with 2k+3
digits, called an extension of N (Proposition 1 of the paper; the entry counts extensions
as trivial).

Formalization notes.
* `IsSol B k a b c` says that the blocks a, b, c form a (2k+1)-digit solution in base B:
  a is a k-digit block with nonzero leading digit (B^(k-1) <= a < B^k), b is a digit (b < B),
  c is a k-digit block (c < B^k, leading zeros allowed, as the paper only requires every digit
  to be in 0..B-1), and (a*B + b)*c = a*(b*B^k + c).
* All digits equal b exactly when a = c = b*(1 + B + ... + B^(k-1)); this is `AllDigitsEqual`.
* `IsExtension B k a b c` says that [a b c] (2k+1 digits) is the extension
  [a'_1 ... a'_(k-1) b b b c'_1 ... c'_(k-1)] of a solution [a' b c'] with 2k-1 digits
  (k-1 >= 1): a = a'*B + b and c = b*B^(k-1) + c'.
* `HasNew B k`: there is a nontrivial solution with 2k+1 digits that is not an extension
  (a new nontrivial solution in 2k+1 digits).
* A composite base is an integer B >= 2 that is not prime. The conjecture: for every composite
  B and every k >= 1, if `HasNew B k` fails then `HasNew B (k+1)` fails (2k+3 = 2(k+1)+1).
-/

namespace OMA.S_oeis_a366412

/-- [a b c] (blocks of k, 1 and k digits, leading digit nonzero) solves P_k in base B. -/
def IsSol (B k a b c : ℕ) : Prop :=
  B ^ (k - 1) ≤ a ∧ a < B ^ k ∧ b < B ∧ c < B ^ k ∧ (a * B + b) * c = a * (b * B ^ k + c)

/-- The repunit 1 + B + ... + B^(k-1). -/
def repunit (B k : ℕ) : ℕ := ∑ i ∈ Finset.range k, B ^ i

/-- All 2k+1 digits of [a b c] are equal (to b). -/
def AllDigitsEqual (B k a b c : ℕ) : Prop := a = b * repunit B k ∧ c = b * repunit B k

/-- No two of a, b, c are 0 and not all digits are equal. -/
def IsNontrivial (B k a b c : ℕ) : Prop :=
  ¬ (a = 0 ∧ b = 0) ∧ ¬ (a = 0 ∧ c = 0) ∧ ¬ (b = 0 ∧ c = 0) ∧ ¬ AllDigitsEqual B k a b c

/-- [a b c] with 2k+1 digits is the extension of a solution [a' b c'] with 2k-1 digits. -/
def IsExtension (B k a b c : ℕ) : Prop :=
  ∃ a' c' : ℕ, 1 ≤ k - 1 ∧ IsSol B (k - 1) a' b c' ∧ a = a' * B + b ∧ c = b * B ^ (k - 1) + c'

/-- There is a new nontrivial solution (not an extension) with 2k+1 digits in base B. -/
def HasNew (B k : ℕ) : Prop :=
  ∃ a b c : ℕ, IsSol B k a b c ∧ IsNontrivial B k a b c ∧ ¬ IsExtension B k a b c

theorem main : ∀ B : ℕ, 2 ≤ B → ¬ B.Prime →
    ∀ k : ℕ, 1 ≤ k → ¬ HasNew B k → ¬ HasNew B (k + 1) := by
  sorry

end OMA.S_oeis_a366412
