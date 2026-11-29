import Mathlib

/-!
# Fixed points of non-constant-length substitutions are not apwenian

Source: https://arxiv.org/abs/2001.10246

Credit: @max-otc

Claim: a fixed point of a substitution of non-constant length over {-1,1} or {0,1} cannot be apwenian.
Conventions: the alphabet is Bool, with true ↦ 1 and false ↦ -1 (resp. 0). The substitution σ is non-erasing and has two letters of different image lengths. The fixed point is the limit of σ^k(c) where σ(c) starts with c and has length ≥ 2. The Hankel determinant is H_n = det (u(i+j)) for 0 ≤ i,j < n, taken over ℤ. A ±1 sequence is apwenian if H_n / 2^(n-1) is odd for all n ≥ 1. A 0-1 sequence is apwenian if H_n is odd for all n ≥ 1.
-/

namespace OMA.S_arxiv_2001_10246

/-- Iterates σ^k(c) of the substitution σ applied to the letter c. -/
def iter (σ : Bool → List Bool) (c : Bool) : ℕ → List Bool
  | 0 => [c]
  | k + 1 => (iter σ c k).flatMap σ

/-- Hankel determinant of an integer sequence. -/
def hankel (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin n => a (i + j))

/-- Apwenian over {-1,1}: H_n / 2^(n-1) is odd (and integral) for all n ≥ 1. -/
def ApwenianPM (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (2 : ℤ) ^ (n - 1) ∣ hankel a n ∧ Odd (hankel a n / 2 ^ (n - 1))

/-- Zero-one apwenian: H_n is odd for all n ≥ 1. -/
def Apwenian01 (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → Odd (hankel a n)

theorem main :
    ∀ (σ : Bool → List Bool) (c : Bool) (u : ℕ → Bool),
      (∀ x, σ x ≠ []) →
      (∃ x y, (σ x).length ≠ (σ y).length) →
      (σ c).head? = some c →
      2 ≤ (σ c).length →
      (∀ k n (h : n < (iter σ c k).length), u n = (iter σ c k)[n]) →
      ¬ ApwenianPM (fun n => if u n then 1 else -1) ∧
      ¬ Apwenian01 (fun n => if u n then 1 else 0) := by
  sorry

end OMA.S_arxiv_2001_10246
