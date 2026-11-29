import Mathlib

/-!
# Banach limit with added properties

Source: https://mathoverflow.net/questions/387433
Credit: @xor2k

The question (S.A., 25 March 2021), after recalling that by Hahn-Banach there is a continuous
linear map `L : ℓ^∞ → ℂ` with 1. `L|_c = L_c` (L extends the limit on convergent sequences)
and 2. `LS = L` on `ℓ^∞` (S the left shift, `(Sa)(n) = a(n+1)`), asks:

Question: Does there exist an L:ℓ^∞ → ℂ, which, besides 1. and 2., also satisfies:
For all k ∈ ℕ, LP_k = L on ℓ^∞, where for k ∈ ℕ, P_k is the following 'projection map':
(P_k a)(n) = a(n^k), n ∈ ℕ, a ∈ ℓ^∞.

Reading choices:
* `ℓ^∞` is the Banach space of bounded complex sequences with the sup norm, Mathlib's
  `lp (fun _ => ℂ) ∞`; sequences are indexed by `ℕ = {1, 2, 3, ...}`, modelled as `ℕ+`.
  (The question does not fix whether `0 ∈ ℕ`; the negative answer and its proof work the same
  way for sequences indexed from `0`.)
* `L` is a continuous complex-linear map, as in the Hahn-Banach sentence the question refers to.
* Condition 1: `L a = α` whenever `a(n) → α`.
* Condition 2: `L b = L a` whenever `b = S a`, i.e. `b(n) = a(n+1)` for all `n`.
* Condition 3: for every `k ≥ 1`, `L b = L a` whenever `b = P_k a`, i.e. `b(n) = a(n^k)`.
  The value `k = 0` is excluded: `P_0 a` is the constant sequence `a(1)`, which would make the
  claim trivially false; the intended range is `k = 1, 2, 3, ...`. (Only `k = 2` matters for
  the answer.)

The positive claim as asked is stated. The page has no answer.
-/

namespace OMA.S_mo_387433

open Filter Topology ENNReal

/-- The Banach space `ℓ^∞` of bounded complex sequences `a(1), a(2), ...`, sup norm. -/
abbrev Linf : Type := lp (fun _ : ℕ+ => ℂ) ∞

/-- A continuous linear functional on `ℓ^∞` that extends the limit, is shift invariant, and is
invariant under every `P_k`, `k ≥ 1`, exists. -/
theorem main : ∃ L : Linf →L[ℂ] ℂ,
    (∀ (a : Linf) (α : ℂ), Tendsto (fun n => a n) atTop (𝓝 α) → L a = α) ∧
    (∀ a b : Linf, (∀ n, b n = a (n + 1)) → L b = L a) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ a b : Linf, (∀ n, b n = a (n ^ k)) → L b = L a) := by
  sorry

end OMA.S_mo_387433
