import Mathlib

/-!
# Ruzsa embedding lemma in F_p^N

Source: https://mathoverflow.net/questions/471961/ruzsa-embedding-lemma-in-mathbbf-pn
Credit: @xor2k

The question (MathOverflow 471961) quotes the following lemma and its proof:
  Lemma. Let A be an additive set in F_p^N such that |kA - kA| <= C|A|, where k >= 1 and
  C >= 1. Then A is Freiman k-isomorphic to a subset of F_p^n, where n is the smallest natural
  number such that p^n >= C|A|.
and asks:
  When we define Omega, we notice that it depends on n, which is the codimension of X, and
  obviously 1 <= n <= N. However, at the end of the proof, in order for the argument to hold,
  we choose n to be the smallest natural number such that p^n >= C|A|, i.e.,
  n = ceil(log_p(C|A|)). How do we know that ceil(log_p(C|A|)) in [1,N]? Actually, I am not
  sure that this is true.

What is stated: the claim of the question, that under the hypotheses of the lemma the number n
(the smallest natural number with p^n >= C|A|) lies in the interval [1, N]. It is false, so
the proof file is a disproof. The lemma itself (the Freiman isomorphism) is not stated. The
page has no answer post.

Reading choices:
* F_p^N is `Fin N → ZMod p` with p prime; an additive set is a nonempty finite subset `A`.
* `kA` is the k-fold sumset `A + ... + A` (k summands), defined recursively from `{0}`, and
  `kA - kA` is the pointwise difference set; `|.|` is `Finset.card`.
* k >= 1 and C >= 1 as in the lemma, C a real number; N >= 1 is assumed (the ambient space is
  nontrivial).
* n is the smallest natural number with p^n >= C|A|, expressed with `IsLeast`; the claim is
  1 <= n and n <= N.
-/

namespace OMA.S_mo_471961

open scoped Pointwise

/-- The `k`-fold sumset `kA = A + ... + A` (`k` summands; `0A = {0}`). -/
def kSum {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => kSum A k + A

/-- Claim of the question: in the Ruzsa embedding lemma for `F_p^N`, the smallest natural
number `n` with `p^n ≥ C|A|` satisfies `1 ≤ n ≤ N`. -/
theorem main :
    ∀ (p N k : ℕ) (C : ℝ) (A : Finset (Fin N → ZMod p)), p.Prime → 1 ≤ N → 1 ≤ k →
      1 ≤ C → A.Nonempty →
      ((kSum A k - kSum A k).card : ℝ) ≤ C * A.card →
      ∀ n : ℕ, IsLeast {m : ℕ | C * A.card ≤ (p : ℝ) ^ m} n → 1 ≤ n ∧ n ≤ N := by
  sorry

end OMA.S_mo_471961
