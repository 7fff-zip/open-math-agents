import Mathlib

/-!
# Extreme values of `L(1, χ_D)` over `𝔽_q[T]` (Lumley, Conjecture 1.5)

Source: Allysa Lumley, *Complex Moments and the distribution of Values of `L(1, χ_D)` over
Function Fields with Applications to Class Numbers*, Mathematika 65 (2019), 236–271,
https://arxiv.org/abs/1804.09847 (v1 of 26 April 2018, the only arXiv version). The conjecture is
Conjecture 1.5 of the introduction, stated right after Proposition 1.4. It is the conjecture
the abstract refers to: *We also obtain Ω-results for the extreme values of `L(1, χ_D)`, which we
conjecture to be best possible*. The Ω-results are Theorem 1.6.

**Setting** (Section 1, *For the remainder of the article…*, and Section 2.1).
* `𝔸 = 𝔽_q[T]` with `q ≡ 1 (mod 4)`. The paper makes this assumption once, *for simplicity*, for
  the whole article. `q` is fixed and `n → ∞`.
* `ℋ_n = {D ∈ 𝔽_q[T] : D monic, square-free, deg D = n}`. Every `n` counts, odd or even. The
  cases `n = 2g + 1` and `n = 2g + 2` are only used for the class number corollaries.
* `|f| = q^{deg f}`. `log` is the base-`q` logarithm and `log_2 = log ∘ log` (`ln` is the
  natural logarithm in the paper).
* `χ_D(f) = (D / f)` is the Kronecker symbol (Section 2.1). For monic `f` it is the Jacobi
  symbol `∏ (D / P_i)^{e_i}` over the factorization `f = ∏ P_i^{e_i}` into monic irreducibles.
  For a monic irreducible `P`, `(D / P) ∈ {0, ±1}` is the quadratic residue symbol
  `D^{(|P| - 1)/2} mod P`. Because `q ≡ 1 (mod 4)`, quadratic reciprocity (Rosen, Theorem 3.5)
  gives `(F / G) = (G / F)` for all monic `F, G` (equation (2.6)). So `χ_D = (· / D)` is a
  Dirichlet character modulo `D`, and it is non-trivial when `D` is square-free of degree `≥ 1`.
* `L(s, χ) = ∑_{f monic} χ(f) |f|^{-s} = ∑_{k ≥ 0} q^{-ks} ∑_{deg f = k} χ(f)`. For a
  non-trivial character modulo `D` the inner sum vanishes for `k ≥ deg D` (equation (2.3),
  Rosen, Proposition 4.3). So `L(1, χ_D) = ∑_{deg f < deg D} χ_D(f) / |f|`, a finite sum. The
  paper uses this form itself in the proof of Proposition 6.2.
* `γ` is the Euler–Mascheroni constant. It enters through Mertens' estimate
  `-∑_{deg P ≤ M} ln(1 - 1/|P|) = ln M + γ + O(1/M)` (Lemma 2.3).
* `ζ_𝔸(2) = ∑_{f monic} |f|^{-2} = (1 - q^{-1})^{-1} = q / (q - 1)` (Section 2.1).

**Conjecture 1.5 (Lumley).** Let `n` be large. Then
`max_{D ∈ ℋ_n} L(1, χ_D) = e^γ (log n + log_2 n) + O(1)` and
`min_{D ∈ ℋ_n} L(1, χ_D) = ζ_𝔸(2) e^{-γ} (log n + log_2 n + O(1))^{-1}`.

**Status.** Theorem 1.6 gives, for every large `N`, monic irreducible `Q_1, Q_2` of degree `N`
(so `Q_1, Q_2 ∈ ℋ_N`) with `L(1, χ_{Q_1}) ≥ e^γ (log N + log_2 N) + O(1)` and
`L(1, χ_{Q_2}) ≤ ζ_𝔸(2) e^{-γ} (log N + log_2 N + O(1))^{-1}`. Here
`log_2 |Q| + log_3 |Q| = log N + log_2 N`, since `log |Q| = N`. That settles one side of each
equality. The other sides, `max ≤ e^γ (log n + log_2 n) + O(1)` and
`min ≥ ζ_𝔸(2) e^{-γ} (log n + log_2 n + O(1))^{-1}`, are open. Unconditionally (Weil's Riemann
Hypothesis) only Proposition 1.4 is known: `|L(1, χ)| ≤ 2 e^γ log n + O(1)` and
`|L(1, χ)| ≥ ζ_𝔸(2) (2 e^γ)^{-1} (log n + O(1))^{-1}`, which are off by a factor 2.
P. Darbar (arXiv:2511.14012, November 2025) extends the range of Theorem 1.2 to
`τ ≤ log n + log_2 n - θ(n)` with `θ(n) → ∞`, and sharpens Theorem 1.6 to
`max ≥ e^γ (log n + log_2 n + C_2(q) + o(1))`, consistent with the conjecture. That paper says
its result falls short of the conjecture. (Its restatement of the conjecture drops the factor
`e^γ`, which Lumley's original has.) No later work proving or disproving Conjecture 1.5 was
found.

## Formalization notes

* `K` is a finite field with `q = Fintype.card K` and `q % 4 = 1`, so `q` is an odd prime power
  `≡ 1 (mod 4)`. Every finite field is isomorphic to one in `Type` (for instance a
  `GaloisField`), so taking `K : Type` loses nothing. The constants `C` and `N₀` depend only on
  `K`, because the paper fixes `q`.
* `residueSymbol D P` is `0` if `P ∣ D`, `1` if `D` is a nonzero square modulo `P`
  (`∃ g, P ∣ g ^ 2 - D`), and `-1` otherwise. For a monic irreducible `P`, `𝔽_q[T]/(P)` is a
  field of odd order `|P|`. There the three cases are exactly `D^{(|P|-1)/2} ≡ 0, 1, -1`
  (Euler's criterion), so this is Lumley's `(D / P)`.
* `chi D f = ∏_{P ∈ normalizedFactors f} residueSymbol D P`. Over a field, `normalize` makes a
  polynomial monic. So `normalizedFactors f` is the multiset of monic irreducible factors of `f`,
  with multiplicity, and for monic `f` its product is `f`. Thus `chi D f` is the
  Jacobi/Kronecker symbol `(D / f) = χ_D(f)` of Section 2.1. Only monic `f` are ever used.
* `monicOfDegree K k` is the finset `{X^k + ∑_{i<k} c_i X^i : c ∈ K^k}`. This is exactly the
  set of monic polynomials of degree `k`, of which there are `q^k`.
* `L1 D = ∑_{k < deg D} ∑_{f monic, deg f = k} χ_D(f) / q^k`. This is Lumley's `L(1, χ_D)`: the
  degree-`k` terms of the Dirichlet series vanish for `k ≥ deg D`, as recalled above. A finite
  sum is used deliberately. The series `∑_f χ_D(f)/|f|` does not converge absolutely, so a
  `tsum` over all monic `f` would be junk (`0`).
* `IsInH n D` is `D ∈ ℋ_n`: `D` monic, `Squarefree D`, `natDegree D = n`.
* `zetaA2 K = (1 - q⁻¹)⁻¹ = ζ_𝔸(2)`.
* `logPlusLogLog K n = log_q n + log_q (log_q n)`, written with `Real.logb`. For large `n` both
  terms are positive and the value tends to infinity. Only large `n` matter.
* Maximum and minimum. `ℋ_n` is finite and, for `n ≥ 1`, nonempty (it contains the monic
  irreducibles of degree `n`). So the maximum and the minimum exist and are attained. `main`
  says they are attained at some `D₀ ∈ ℋ_n` and pins down their values. `O(1)` becomes: there
  are `C` and `N₀` such that for every `n ≥ N₀`:
  `|max - e^γ (log_q n + log_q log_q n)| ≤ C`, and
  `min = ζ_𝔸(2) e^{-γ} (log_q n + log_q log_q n + c)⁻¹` for some `c` with `|c| ≤ C`.
  One constant `C` for both parts is equivalent to two constants: take their maximum.
* Lean's `x⁻¹ = 0` at `x = 0` does no harm. `L(1, χ_D) > 0` for `D ∈ ℋ_n`, `n ≥ 1` (the
  `L`-function is a polynomial in `u = q^{-s}` with real coefficients, value `1` at `u = 0`, and
  by Weil's Riemann Hypothesis no zero with `|u| < q^{-1/2}`). So the equation for the minimum
  forces `log_q n + log_q log_q n + c > 0`. Then it is exactly the paper's equation.
-/

namespace OMA.S_arxiv_1804_09847

open Polynomial

open scoped Classical

/-- The quadratic residue symbol `(D / P)` for a monic irreducible `P`: `0` if `P ∣ D`, `1` if
`D` is a nonzero square modulo `P`, `-1` otherwise. -/
noncomputable def residueSymbol {K : Type} [Field K] (D P : K[X]) : ℤ :=
  if P ∣ D then 0 else if ∃ g : K[X], P ∣ g ^ 2 - D then 1 else -1

/-- Lumley's `χ_D(f) = (D / f)`: the product of `(D / P)` over the monic irreducible factors `P`
of `f`, counted with multiplicity. -/
noncomputable def chi {K : Type} [Field K] (D f : K[X]) : ℤ :=
  ((UniqueFactorizationMonoid.normalizedFactors f).map (residueSymbol D)).prod

/-- The monic polynomials of degree `m` over the finite field `K`. -/
noncomputable def monicOfDegree (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  Finset.univ.image fun c : Fin m → K => X ^ m + ∑ i : Fin m, C (c i) * X ^ (i : ℕ)

/-- `L(1, χ_D) = ∑_{f monic, deg f < deg D} χ_D(f) / q^{deg f}`. The terms of the Dirichlet
series with `deg f ≥ deg D` add up to zero degree by degree. -/
noncomputable def L1 {K : Type} [Field K] [Fintype K] (D : K[X]) : ℝ :=
  ∑ k ∈ Finset.range D.natDegree, ∑ f ∈ monicOfDegree K k,
    (chi D f : ℝ) / (Fintype.card K : ℝ) ^ k

/-- `D ∈ ℋ_n`: `D` is monic, square-free and of degree `n`. -/
def IsInH {K : Type} [Field K] (n : ℕ) (D : K[X]) : Prop :=
  D.Monic ∧ Squarefree D ∧ D.natDegree = n

/-- `ζ_𝔸(2) = (1 - q⁻¹)⁻¹`, the zeta function of `𝔽_q[T]` at `2`. -/
noncomputable def zetaA2 (K : Type) [Fintype K] : ℝ :=
  (1 - (Fintype.card K : ℝ)⁻¹)⁻¹

/-- `log n + log_2 n` with `log = log_q`: `log_q n + log_q (log_q n)`. -/
noncomputable def logPlusLogLog (K : Type) [Fintype K] (n : ℕ) : ℝ :=
  Real.logb (Fintype.card K) n + Real.logb (Fintype.card K) (Real.logb (Fintype.card K) n)

/-- Lumley's Conjecture 1.5 (arXiv:1804.09847). Fix a finite field `𝔽_q` with `q ≡ 1 (mod 4)`.
For all large `n`, `max_{D ∈ ℋ_n} L(1, χ_D) = e^γ (log_q n + log_q log_q n) + O(1)` and
`min_{D ∈ ℋ_n} L(1, χ_D) = ζ_𝔸(2) e^{-γ} (log_q n + log_q log_q n + O(1))⁻¹`. -/
theorem main :
    ∀ (K : Type) [Field K] [Fintype K], Fintype.card K % 4 = 1 →
      ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        (∃ D₀ : K[X], IsInH n D₀ ∧ (∀ D : K[X], IsInH n D → L1 D ≤ L1 D₀) ∧
          |L1 D₀ - Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n| ≤ C) ∧
        (∃ D₀ : K[X], IsInH n D₀ ∧ (∀ D : K[X], IsInH n D → L1 D₀ ≤ L1 D) ∧
          ∃ c : ℝ, |c| ≤ C ∧
            L1 D₀ = zetaA2 K * Real.exp (-Real.eulerMascheroniConstant) *
              (logPlusLogLog K n + c)⁻¹) := by
  sorry

end OMA.S_arxiv_1804_09847
