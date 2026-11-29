import Mathlib

/-!
# Odd moments in the distribution of primes: the size of `R_k(h)` for odd `k`

Source: Vivian Kuperberg, *Odd moments in the distribution of primes*,
https://arxiv.org/abs/2109.03767 (v1 2021, v3 2024; published in *Algebra & Number Theory*
19(4), 2025), Conjecture 1.1. It is worded the same way in v1 and v3. Kuperberg notes that
Lemke Oliver and Soundararajan mentioned it earlier (*Unexpected biases in the distribution of
consecutive primes*, arXiv:1603.03720, §2).

**Conjecture 1.1.** Let `k ≥ 3` be an odd integer, and let `h > 1`. With `R_k(h)` defined as
below, `R_k(h) ≍ h^{(k-1)/2} (log h)^{(k+1)/2}`.

The definitions are those of Kuperberg §1. They follow Montgomery and Soundararajan,
*Primes in short intervals*, Comm. Math. Phys. 252 (2004), arXiv:math/0409258, §1.

* For a finite set `𝒟` of integers, `ν_p(𝒟)` is the number of distinct residue classes
  modulo `p` among the elements of `𝒟`. The singular series is the product over all
  primes `p`:
  `𝔖(𝒟) = ∏_p (1 - 1/p)^{-|𝒟|} (1 - ν_p(𝒟)/p)`.
* `𝔖₀(𝒟) = ∑_{𝒯 ⊆ 𝒟} (-1)^{|𝒟 \ 𝒯|} 𝔖(𝒯)`, so that `𝔖(𝒟) = ∑_{𝒯 ⊆ 𝒟} 𝔖₀(𝒯)`.
* `R_k(h) = ∑ 𝔖₀({d_1, …, d_k})`. The sum is over `d_1, …, d_k` with `1 ≤ d_i ≤ h`
  and the `d_i` distinct.

## Formalization notes

* **The Euler product converges, so `∏'` takes no junk value.** `𝔖(𝒟)` is
  `∏' p : Nat.Primes, localFactor 𝒟 p`. Every factor is a genuine real number, because
  `1 - 1/p ≥ 1/2` for every prime `p`.
  - Writing `k = |𝒟|`, once `p` exceeds `2 · max |d|`, the residues of the elements of `𝒟` are
    distinct, so `ν_p(𝒟) = k`. The factor is then `(1 - 1/p)^{-k} (1 - k/p) = 1 + O_k(1/p²)`.
  - The product is therefore absolutely convergent, as Montgomery and Soundararajan note,
    and Mathlib's `Multipliable` holds. So `∏'` is the true value, not the junk value `1` of
    a divergent product.
  - The value is `0` exactly when `ν_p(𝒟) = p` for some prime `p`. Then a factor vanishes
    and the partial products are eventually `0`.
* **Empty set.** `𝔖(∅) = 1`, since every factor equals `1`. This is the convention
  `𝔖(∅) = 𝔖₀(∅) = 1` stated by Montgomery–Soundararajan and by Lemke Oliver–Soundararajan.
  So the term `𝒯 = ∅` contributes `(-1)^{|𝒟|}` to `𝔖₀(𝒟)`.
* **Sign convention.** The sign `(-1)^{|𝒟 \ 𝒯|}` is Kuperberg's, and Lemke Oliver and
  Soundararajan use the same one. It is the sign that comes from expanding
  `∏_i (Λ(n + d_i) - 1)`, and the only one consistent with the inversion
  `𝔖(𝒟) = ∑_{𝒯 ⊆ 𝒟} 𝔖₀(𝒯)`. Display (5) of arXiv:math/0409258 prints `(-1)^{card 𝓘}`
  instead. That differs by the factor `(-1)^{|𝒟|}`, which flips the sign of `R_k` for odd
  `k`. The order-of-magnitude statement below does not depend on this sign.
* **Ordered tuples.** `R_k(h)` sums over ordered `k`-tuples of distinct integers in
  `[1, h]`, so each `k`-element subset of `[1, h]` is counted `k!` times. Montgomery and
  Soundararajan say this, and Kuperberg's §5 writes `R_3(h)/6` as the sum over
  `d_1 < d_2 < d_3`. Formally the tuples are the injective maps `d : Fin k → ℤ` with values
  in `Finset.Icc 1 h`, and `𝒟 = {d_1, …, d_k}` is the image of `d`. The factor `k!` does not
  affect `≍`; it is kept to match the paper.
* **`h` is an integer and the statement is asymptotic.** `R_k(h)` depends only on `⌊h⌋`.
  The right side changes by a factor tending to `1` when `h` is replaced by `⌊h⌋`. So the
  conjecture for integers `h → ∞` is equivalent to the conjecture for real `h → ∞`.
  Theorem 2 of Montgomery–Soundararajan likewise takes `h` to be an integer.
  - "Let `h > 1`" cannot mean that the bounds hold uniformly for every `h > 1`. For
    `1 < h < k` there are no `k` distinct integers in `[1, h]`, so `R_k(h) = 0` while the
    right side is positive.
  - The relation is therefore read as `h → ∞`, with implied constants and threshold
    depending on `k`.
* **`≍` is `=Θ[atTop]` (`Asymptotics.IsTheta`).** This means there are `c, C > 0` such that
  `c · h^{(k-1)/2} (log h)^{(k+1)/2} ≤ |R_k(h)| ≤ C · h^{(k-1)/2} (log h)^{(k+1)/2}` for
  all large `h`. It is an order-of-magnitude statement and does not fix the sign of
  `R_k(h)`. formal-conjectures uses the same encoding of `≍`, for example in Erdős problems
  1023 and 1025. The signed reading
  would also require `R_k(h) > 0` eventually for every odd `k`, which the sources do not
  support:
  - Lemke Oliver and Soundararajan phrase the expectation as "the actual size of the sum".
  - The paper notes that for odd `k` it is not known, even heuristically, which terms give
    the main term, nor the constant in front of it.
  - The paper's numerics fit `R_3(h)` to a positive multiple of `h (log h)^2`. A direct
    floating-point computation of the definitions below, made for this formalization,
    gives `R_5(h) < 0` for every `5 ≤ h ≤ 80`. At `h = 80` it is about
    `-22 h² (log h)³`.
* **`k = 1` is excluded, as in the paper.** `R_1(h) = 0`, because `𝔖({d}) = 1 = 𝔖(∅)` makes
  `𝔖₀({d}) = 0`. The exponents `(k - 1) / 2` and `(k + 1) / 2` are natural-number
  divisions, which are exact for odd `k`. `Real.log` is the natural logarithm.
-/

namespace OMA.S_arxiv_2109_03767

open Filter Asymptotics

/-- `ν_p(𝒟)`: the number of distinct residue classes modulo `p` among the elements of `𝒟`. -/
def nu (p : ℕ) (D : Finset ℤ) : ℕ :=
  (D.image (fun d : ℤ => (d : ZMod p))).card

/-- The factor `(1 - 1/p)^{-|𝒟|} (1 - ν_p(𝒟)/p)` of the singular series at the prime `p`. -/
noncomputable def localFactor (D : Finset ℤ) (p : ℕ) : ℝ :=
  ((1 - 1 / (p : ℝ)) ^ D.card)⁻¹ * (1 - (nu p D : ℝ) / p)

/-- The singular series `𝔖(𝒟) = ∏_p (1 - 1/p)^{-|𝒟|} (1 - ν_p(𝒟)/p)`, product over all
primes `p`. -/
noncomputable def singularSeries (D : Finset ℤ) : ℝ :=
  ∏' p : Nat.Primes, localFactor D p

/-- The modified singular series `𝔖₀(𝒟) = ∑_{𝒯 ⊆ 𝒟} (-1)^{|𝒟 \ 𝒯|} 𝔖(𝒯)`. -/
noncomputable def singularSeriesZero (D : Finset ℤ) : ℝ :=
  ∑ T ∈ D.powerset, (-1 : ℝ) ^ (D \ T).card * singularSeries T

/-- `R_k(h)`: the sum of `𝔖₀({d_1, …, d_k})` over ordered `k`-tuples `(d_1, …, d_k)` of
distinct integers with `1 ≤ d_i ≤ h`. -/
noncomputable def R (k h : ℕ) : ℝ :=
  ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc (1 : ℤ) h) with Function.Injective d,
    singularSeriesZero (Finset.univ.image d)

/-- Conjecture 1.1 of Kuperberg (arXiv:2109.03767): for every odd `k ≥ 3`,
`R_k(h) ≍ h^{(k-1)/2} (log h)^{(k+1)/2}` as `h → ∞`. -/
theorem main :
    ∀ k : ℕ, Odd k → 3 ≤ k →
      (fun h : ℕ => R k h) =Θ[atTop]
        (fun h : ℕ => (h : ℝ) ^ ((k - 1) / 2) * Real.log h ^ ((k + 1) / 2)) := by
  sorry

end OMA.S_arxiv_2109_03767
