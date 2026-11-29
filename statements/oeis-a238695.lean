import Mathlib

/-!
# OEIS A238695: decimal expansion of Product_{k>=0} (1+1/k!)

Source: https://oeis.org/A238695
Credit: Sudharsan Rajendiran

The constant `c = Product_{k>=0} (1 + 1/k!) = 7.3643082723...` is, according to the entry,
conjectured to be irrational, transcendental and normal (none of these has been shown). We state
all three claims as a conjunction, with normal read as normal in base 10 (the entry is a decimal
expansion).

Formalization conventions: the product is introduced as the limit of its partial products
`prod_{k<N} (1 + 1/k!)` (we quantify over any real `c` that is this limit, avoiding `tprod`
junk values). Transcendence is `Transcendental ℚ c`. The decimal digits after the point are
`d(i) = floor(c * 10^(i+1)) mod 10` for `i ≥ 0`; `c` is normal in base 10 if for every `k ≥ 1`
and every word `w` of `k` decimal digits, the proportion of starting positions `i < N` at which
`d(i), ..., d(i+k-1)` equals `w` tends to `10^(-k)`.
-/

namespace OMA.S_oeis_a238695

/-- The `i`-th decimal digit after the point of `x` (`i = 0` is the first digit after the point). -/
noncomputable def digit (x : ℝ) (i : ℕ) : ℕ :=
  (Int.floor (x * 10 ^ (i + 1)) % 10).toNat

/-- `x` is normal in base 10: every block of `k` digits occurs with limiting frequency `10^(-k)`. -/
def NormalBase10 (x : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w : Fin k → ℕ, (∀ j, w j < 10) →
    Filter.Tendsto
      (fun N : ℕ =>
        ((Finset.range N).filter fun i => ∀ j : Fin k, digit x (i + j.val) = w j).card / (N : ℝ))
      Filter.atTop (nhds (1 / 10 ^ k))

open Classical in
theorem main :
    ∀ c : ℝ,
      Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
        Filter.atTop (nhds c) →
      Irrational c ∧ Transcendental ℚ c ∧ NormalBase10 c := by
  sorry

end OMA.S_oeis_a238695
