import Mathlib

/-!
# Gaussian moments of primes in arithmetic progressions

Source: https://arxiv.org/abs/2010.05944

Conjecture 1.8 of Régis de la Bretèche and Daniel Fiorilli, *Moments of moments of primes in
arithmetic progressions* (arXiv v1 of 12 Oct 2020 and v2 of 15 Jun 2023; Conjecture 1.8 and every
definition it uses read the same in both versions). The abstract calls it the conjecture on the
moments with a precise associated range of validity.

## The conjecture, as printed

Let `ε > 0`, `n ≥ 1`, `δ > 0` and `η ∈ S_δ`. In the range `(log₂ x)^{1+ε} ≤ q ≤ x^{1-ε}` and for
fixed `n`, `M_n(x, q; η) = (μ_n + o_{q,x→∞}(1)) (α(η²) log q / φ(q))^{n/2}`.

The definitions, all from Section 1 of the paper:
* `η̂(ξ) = ∫_ℝ η(t) e^{-2πiξt} dt`.
* `S_δ ⊂ L¹(ℝ)` is the set of non-trivial differentiable even `η : ℝ → ℝ` with
  `η(t), η'(t) ≪ e^{-(1/2+δ)|t|}` for all `t` and `0 ≤ η̂(ξ) ≪ (|ξ|+1)^{-1} (log(|ξ|+2))^{-2-δ}`
  for all `ξ`.
* `ψ_η(x; q, a) = ∑_{n ≥ 1, n ≡ a mod q} Λ(n) n^{-1/2} η(log(n/x))` and
  `ψ_η(x, χ_{0,q}) = ∑_{n ≥ 1, (n, q) = 1} Λ(n) n^{-1/2} η(log(n/x))`.
* `M_n(x, q; η) = φ(q)⁻¹ ∑_{a mod q, (a, q) = 1} (ψ_η(x; q, a) - ψ_η(x, χ_{0,q}) / φ(q))^n`.
* `α(h) = ĥ(0) = ∫_ℝ h`.
* `μ_n = (2m)! / (2^m m!)` if `n = 2m`, and `μ_n = 0` otherwise (the Gaussian moments).

## Encoding

* `IsAdmissibleWeight δ η` is `η ∈ S_δ`, clause by clause:
  - non-trivial: `∃ t, η t ≠ 0`;
  - `Differentiable ℝ η` and `η (-t) = η t`;
  - `MeasureTheory.Integrable η`, for `S_δ ⊂ L¹(ℝ)` (the decay bound and continuity imply it);
  - `η(t), η'(t) ≪ e^{-(1/2+δ)|t|}`: one constant `C` bounding both `|η t|` and `|deriv η t|` by
    `C e^{-(1/2+δ)|t|}`. A shared constant is equivalent to two separate ones (take the larger);
  - `0 ≤ η̂(ξ)`, an inequality between complex numbers: imaginary part `0` and real part `≥ 0`.
    For real, even, integrable `η` the imaginary part is `0` anyway. The bound is
    `‖η̂ ξ‖ ≤ C ((|ξ| + 1)⁻¹ log(|ξ| + 2)^{-(2+δ)})`, with `Real.rpow` on the base
    `log(|ξ| + 2) ≥ log 2 > 0`.
  `η̂` is Mathlib's `𝓕` on `ℝ → ℂ`. `Real.fourier_real_eq_integral_exp_smul` gives
  `𝓕 f ξ = ∫ t, exp(-2πitξ) f t`, which is the paper's normalization.
* `psiEta η x q a` is `ψ_η(x; q, a)` and `psiEtaPrincipal η x q` is `ψ_η(x, χ_{0,q})`, as `tsum`s
  over `n : ℕ`. `Nat.ModEq q n a` means `n % q = a % q`. The `n = 0` term vanishes since `Λ 0 = 0`.
  For `x > 0`, the decay bound gives `|n-th term| ≤ C x^{1/2+δ} Λ(n) n^{-1-δ}`, so both series
  converge absolutely. Each `tsum` is therefore the value of the series, not Mathlib's junk `0`.
* `moment n x q η` is `M_n(x, q; η)`. The reduced residues are the `a ∈ [0, q)` with `(a, q) = 1`,
  and there are `φ(q)` of them. The `n`-th power is the natural-number power.
* `alpha η = ∫ t, η t ^ 2` is `α(η²)`, as printed in Conjecture 1.8. Elsewhere (Theorems 1.1, 1.2,
  1.3 and 1.7) the paper writes `α(η̂²) = ∫ η̂(ξ)² dξ`. The two agree: `η` is real and even, so `η̂`
  is real and `η̂² = |η̂|²`, and Plancherel gives `∫ |η̂|² = ∫ |η|²`. The reading of `α` is therefore
  immaterial. For `η ∈ S_δ`, `η` is continuous, bounded and integrable but not identically zero.
  So `η²` is integrable and `alpha η > 0`.
* `gaussianMoment n` is `μ_n`: `n! / (2^{n/2} (n/2)!)` for even `n`, with natural division `n / 2`,
  and `0` for odd `n`. So `μ_1 = μ_3 = 0`, `μ_2 = 1`, `μ_4 = 3`, `μ_6 = 15` and
  `μ_{2m} = (2m - 1)!!`.
* `log₂` is the iterated logarithm `log log`. The paper also writes `log₃ x`, and Remark 1.3 turns
  the condition `q ≤ (log T)^{1-ε}`, for `x = e^t` with `t ≤ T`, into `q ≤ (log₂ x)^{1-ε}`. So
  `(log₂ x)^{1+ε}` is `Real.log (Real.log x) ^ (1 + ε)`, `x^{1-ε}` is `x ^ (1 - ε)`, and `(·)^{n/2}`
  has exponent `(n : ℝ) / 2`. All three powers are `Real.rpow`. The base
  `B = α(η²) log q / φ(q)` is positive for `q ≥ 2`. For `n = 2m`, `B^{n/2} = B^m`.
* `M_n = (μ_n + o_{q,x→∞}(1)) B^{n/2}` is stated as follows. For every `c > 0` there is an `X` such
  that for every real `x ≥ X` and every integer `q` with `(log₂ x)^{1+ε} ≤ q ≤ x^{1-ε}`,
  `|M_n - μ_n B^{n/2}| ≤ c B^{n/2}`. In the region `(log₂ x)^{1+ε} ≤ q ≤ x^{1-ε}`, `x → ∞` forces
  `q → ∞`, and `q → ∞` forces `x → ∞`. So the joint limit `q, x → ∞` within the range is the limit
  `x → ∞` taken uniformly in `q`. `X` may depend on the fixed data `ε, n, δ, η` and on `c`. Values
  `x < X`, where `log log x` can be `≤ 0`, play no role. For odd `n` the statement reads
  `M_n = o(B^{n/2})`. For `ε ≥ 1` the range is empty once `x` is large, which is harmless.

## Checks

A scratch file proves the following in Lean, with no `sorry` and only the standard axioms:
* `n = 1`: for every `η ∈ S_δ`, `x > 0` and `q ≥ 1`, `M_1(x, q; η) = 0` exactly, because the
  `φ(q)` values `ψ_η(x; q, a)` add up to `ψ_η(x, χ_{0,q})`. This agrees with `μ_1 = 0`.
* The lower end of the range matters: for `q = 2` there is a single reduced class and
  `M_n(x, 2; η) = 0` for every `n ≥ 1`, while `μ_2 = 1`. The range `q ≥ (log₂ x)^{1+ε}` rules out
  every fixed `q`. Remark 1.6 explains why the range is cut off at both ends. For
  `ε log₂ x / log₃ x ≤ q ≤ ε log₂ x`, the moments with the classical weight can exceed the
  prediction by a factor `(log₂ x / q)^m`. For `q` very close to `x`, the asymptotic fails.
* `S_δ` is not empty, so `main` is not vacuous: the Gaussian `e^{-πt²}`, which is its own Fourier
  transform, lies in `S_δ` for every `δ > 0`.
* `alpha η > 0` for every `η ∈ S_δ`, and the series defining `ψ_η` converge absolutely.
* For even `n`, `main` gives `Asymptotics.IsEquivalent` (`~`) along `x → ∞` for every choice of
  `q = Q(x)` in the range.

Consistency with known results, checked outside Lean:
* `n = 2` and the classical weight: for `η_0(t) = e^{t/2} 1_{t ≤ 0}` (which is not in `S_δ`), the
  paper notes that `ψ_{η_0}(x; q, a) = ψ(x; q, a) / √x`. Also `α(η_0²) = 1`. The prediction becomes
  `∑_{(a,q)=1} (ψ(x; q, a) - ψ(x, χ_{0,q}) / φ(q))² ~ x log q`. That is the size given, on average
  over `q ≤ Q` with `x (log x)^{-A} ≤ Q ≤ x`, by the Montgomery–Hooley asymptotic
  `∑_{q ≤ Q} ∑_{(a,q)=1} (ψ(x; q, a) - x / φ(q))² ~ Q x log Q`. This refines the
  Barban–Davenport–Halberstam upper bound, so the normalization by `φ(q)` and by `√x` is the
  standard one.
* The paper's own results agree. Under GRH and LI, Theorem 1.7 gives the limiting mean
  `μ_{2m} ((α(η̂²) log q + β_q(η̂²)) / φ(q))^m + O_m((log q)^m / φ(q)^{m+1})`. Here
  `β_q(η̂²) = O(log log q)`, because `∑_{p ∣ q} log p / (p - 1) ≪ log log q`. So that mean is
  `~ μ_{2m} (α log q / φ(q))^m`, which is Conjecture 1.8's main term. Theorems 1.1 and 1.2 give
  matching unconditional Ω-results.
* Numerics with `η(t) = e^{-πt²}` (so `α = 1/√2`), averaging over six values of `x` from
  `3·10⁵` to about `1.9·10⁶`, for `q = 101, 211, 401, 601, 1009, 1200`:
  - `M_2 / ((α log q + β_q) / φ(q))` lies between `0.94` and `1.03` (against the bare main term
    `α log q / φ(q)` without the negative secondary term `β_q`, the ratio is `0.47`–`0.74` at
    these small moduli);
  - `M_4 / M_2²` lies between `2.91` and `3.37` (`μ_4 = 3`);
  - `M_3 / M_2^{3/2}` lies between `-0.17` and `0.11` (`μ_3 = 0`).

## Scope

`main` is exactly Conjecture 1.8. Two further statements in the paper are left out:
* Remark 1.6 also conjectures the same asymptotic for the classical weight `η_0`. That weight is
  not in `S_δ`, and the claim appears only in a remark.
* Conjecture 1.9, the Gaussian distribution of the unweighted `ψ(x; q, a)` over residues `a`
  (which follows from the classical-weight case of Remark 1.6; the paper calls both 1.8 and 1.9
  `q`-analogues of Montgomery–Soundararajan), is a separate labelled conjecture.
-/

namespace OMA.S_arxiv_2010_05944

open scoped FourierTransform

noncomputable def gaussianMoment (n : ℕ) : ℝ :=
  if Even n then (n.factorial : ℝ) / (2 ^ (n / 2) * ((n / 2).factorial : ℝ)) else 0

def IsAdmissibleWeight (δ : ℝ) (η : ℝ → ℝ) : Prop :=
  (∃ t : ℝ, η t ≠ 0) ∧
  Differentiable ℝ η ∧
  (∀ t : ℝ, η (-t) = η t) ∧
  MeasureTheory.Integrable η ∧
  (∃ C : ℝ, ∀ t : ℝ,
    |η t| ≤ C * Real.exp (-(1 / 2 + δ) * |t|) ∧
      |deriv η t| ≤ C * Real.exp (-(1 / 2 + δ) * |t|)) ∧
  ∃ C : ℝ, ∀ ξ : ℝ,
    (𝓕 (fun t : ℝ => (η t : ℂ)) ξ).im = 0 ∧
      0 ≤ (𝓕 (fun t : ℝ => (η t : ℂ)) ξ).re ∧
      ‖𝓕 (fun t : ℝ => (η t : ℂ)) ξ‖ ≤
        C * ((|ξ| + 1)⁻¹ * Real.log (|ξ| + 2) ^ (-(2 + δ)))

noncomputable def psiEta (η : ℝ → ℝ) (x : ℝ) (q a : ℕ) : ℝ :=
  ∑' n : ℕ, if Nat.ModEq q n a then
    ArithmeticFunction.vonMangoldt n / Real.sqrt n * η (Real.log ((n : ℝ) / x)) else 0

noncomputable def psiEtaPrincipal (η : ℝ → ℝ) (x : ℝ) (q : ℕ) : ℝ :=
  ∑' n : ℕ, if Nat.Coprime n q then
    ArithmeticFunction.vonMangoldt n / Real.sqrt n * η (Real.log ((n : ℝ) / x)) else 0

noncomputable def moment (n : ℕ) (x : ℝ) (q : ℕ) (η : ℝ → ℝ) : ℝ :=
  (1 / (Nat.totient q : ℝ)) *
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (psiEta η x q a - psiEtaPrincipal η x q / (Nat.totient q : ℝ)) ^ n

noncomputable def alpha (η : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, η t ^ 2

theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      ∀ η : ℝ → ℝ, IsAdmissibleWeight δ η →
        ∀ c : ℝ, 0 < c → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
          Real.log (Real.log x) ^ (1 + ε) ≤ (q : ℝ) → (q : ℝ) ≤ x ^ (1 - ε) →
            |moment n x q η -
                gaussianMoment n * (alpha η * Real.log q / (Nat.totient q : ℝ)) ^ ((n : ℝ) / 2)| ≤
              c * (alpha η * Real.log q / (Nat.totient q : ℝ)) ^ ((n : ℝ) / 2) := by
  sorry

end OMA.S_arxiv_2010_05944
