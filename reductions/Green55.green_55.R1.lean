import FormalConjectures.GreensOpenProblems.«55»

-- Reduction Green55.green_55.R1 of Ben Green's Open Problem 55
-- Credit: @Oceanswave

/-!
# Reciprocal-Scale & Explicit Bilinear-Matrix Reduction of Ben Green's Open Problem 55

Reduces Ben Green's Open Problem 55 (the diagonal-direction inverse conjecture on `𝔽_p^n × 𝔽_p^n`)
into two exact, lossless components:
1. `H1`: **Reciprocal-Scale `C(δ)` Synthesis & Matrix-to-Bilinear-Map Bridge** — constructs the
   global correlation function `C : ℝ → ℝ` from countable reciprocal thresholds `δ = 1 / k`
   (`k = ⌈1 / δ⌉₊ ≥ 1`), and lifts an explicit matrix `M : Fin n → Fin n → ZMod p` into the
   bilinear map `B : 𝔽 p n →ₗ[ZMod p] 𝔽 p n →ₗ[ZMod p] ZMod p` given by
   `B x y = ∑ i, ∑ j, x i * M i j * y j`.
2. `H2`: **Countable-Threshold Matrix Inverse Core** — for every odd prime `p` and `k ≥ 1`,
   there exists `c > 0` such that every 1-bounded `f : 𝔽 p n × 𝔽 p n → ℂ` (`n ≥ 1`) with
   average diagonal box-norm⁴ at least `1 / k` correlates by at least `c` with
   `a(x) b(y) c(x - y) e_p(∑ i, ∑ j, x i * M i j * y j)`.
-/

namespace OMA.R_Green55_green_55_R1

open scoped BigOperators Classical
open Complex

/-- Reciprocal-scale `C(δ)` synthesis and matrix-to-bilinear-map bridge: countable `1 / k`
correlation with explicit bilinear matrices implies `Green55.green_55`. -/
def H1 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (k : ℕ), 1 ≤ k →
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : 𝔽 p n × 𝔽 p n → ℂ) (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_h_bound : (1 / (p ^ n : ℝ)) *
          ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ 1 / (k : ℝ)),
        ∃ (a b g : 𝔽 p n → ℂ) (M : Fin n → Fin n → ZMod p),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖g x‖ ≤ 1) ∧
          ‖(1 / (p ^ (2 * n) : ℝ)) * ∑ x : 𝔽 p n, ∑ y : 𝔽 p n,
            f (x, y) * star (a x * b y * g (x - y) *
              ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j))‖ ≥ c) →
  ∀ (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2), ∃ C : ℝ → ℝ, (∀ δ > 0, 0 < C δ) ∧
    ∀ (δ : ℝ) (_hδ : 0 < δ) (n : ℕ) (_hn : 1 ≤ n)
      (f : 𝔽 p n × 𝔽 p n → ℂ) (_hf : ∀ x, ‖f x‖ ≤ 1) (_hδ_le : δ ≤ 1)
      (_h_bound : (1 / (p ^ n : ℝ)) *
        ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ δ),
      ∃ (a b c : 𝔽 p n → ℂ) (B : 𝔽 p n →ₗ[ZMod p] 𝔽 p n →ₗ[ZMod p] ZMod p),
        (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖c x‖ ≤ 1) ∧
        ‖(1 / (p ^ (2 * n) : ℝ)) * ∑ x : 𝔽 p n, ∑ y : 𝔽 p n,
          f (x, y) * star (a x * b y * c (x - y) * ZMod.stdAddChar (B x y))‖ ≥ C δ

/-- Countable-threshold matrix inverse core: for every odd prime `p` and integer `k ≥ 1`, there is
`c > 0` such that average diagonal box-norm⁴ `≥ 1 / k` implies correlation `≥ c` with
`a(x) b(y) g(x - y) e_p(xᵀ M y)`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (k : ℕ), 1 ≤ k →
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (_hn : 1 ≤ n)
        (f : 𝔽 p n × 𝔽 p n → ℂ) (_hf : ∀ x, ‖f x‖ ≤ 1)
        (_h_bound : (1 / (p ^ n : ℝ)) *
          ∑ h : 𝔽 p n, Green55.boxNorm4 (multiplicativeDerivative (h, h) f) ≥ 1 / (k : ℝ)),
        ∃ (a b g : 𝔽 p n → ℂ) (M : Fin n → Fin n → ZMod p),
          (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧ (∀ x, ‖g x‖ ≤ 1) ∧
          ‖(1 / (p ^ (2 * n) : ℝ)) * ∑ x : 𝔽 p n, ∑ y : 𝔽 p n,
            f (x, y) * star (a x * b y * g (x - y) *
              ZMod.stdAddChar (∑ i : Fin n, ∑ j : Fin n, x i * M i j * y j))‖ ≥ c

theorem main : H1 → H2 → type_of% @Green55.green_55 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Green55_green_55_R1
