import Mathlib

/-!
# MathOverflow 252688: partitions into odd parts vs hooks and symplectic contents

Source: https://mathoverflow.net/questions/252688
Credit: Sudharsan Rajendiran

For a partition `λ` with conjugate `λ'`, the hook length of the cell `(i,j)` is
`h(i,j) = λ_i + λ'_j - i - j + 1`, and the symplectic content is
`c_sp(i,j) = λ_i + λ_j - i - j + 2` if `i > j` and `c_sp(i,j) = i + j - λ'_i - λ'_j` if `i ≤ j`.
The question (2016) proposes, without proof, the generating function
`∑_n x^n ∑_{λ ⊢ n} ∏_{□ ∈ λ} c_sp(□)^2/h(□)^2 = ∏_{j ≥ 1} 1/(1 - x^{4j-2})`,
and its corollary `P_odd(n) = ∑_{λ ⊢ 2n} (∏_{□ ∈ λ} c_sp(□)/h(□))^2`, where `P_odd(n)` is the number
of partitions of `n` into odd parts. We state both as a conjunction.

Conventions: the coefficient of `x^n` in `∏_{j ≥ 1} 1/(1 - x^{4j-2})` is the number of partitions of
`n` all of whose parts are `≡ 2 (mod 4)`, so the generating-function claim is stated coefficientwise.
Partitions are `Nat.Partition n`; cells are `(i,j)` with `1 ≤ i ≤ ℓ(λ)` and `1 ≤ j ≤ λ_i` (1-indexed);
`λ'_j` is the number of parts `≥ j`, and `λ_i` is computed as the number of `j ∈ [1,n]` with
`λ'_j ≥ i`. The products are computed in `ℚ`.
-/

namespace OMA.S_mo_252688

/-- The conjugate part `λ'_j`: the number of parts of `p` that are at least `j`. -/
def conj {n : ℕ} (p : Nat.Partition n) (j : ℕ) : ℕ :=
  (p.parts.filter (fun x => j ≤ x)).card

/-- The part `λ_i` (1-indexed, `0` beyond the length): the number of `j ∈ [1,n]` with `λ'_j ≥ i`. -/
def row {n : ℕ} (p : Nat.Partition n) (i : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun j => i ≤ conj p j)).card

/-- The hook length `h(i,j) = λ_i + λ'_j - i - j + 1`. -/
def hook {n : ℕ} (p : Nat.Partition n) (i j : ℕ) : ℤ :=
  (row p i : ℤ) + conj p j - i - j + 1

/-- The symplectic content `c_sp(i,j)`. -/
def csp {n : ℕ} (p : Nat.Partition n) (i j : ℕ) : ℤ :=
  if j < i then (row p i : ℤ) + row p j - i - j + 2 else (i : ℤ) + j - conj p i - conj p j

/-- `∏_{□ ∈ λ} c_sp(□)/h(□)` over the cells of the Young diagram of `p`. -/
def ratioProd {n : ℕ} (p : Nat.Partition n) : ℚ :=
  ∏ i ∈ Finset.Icc 1 p.parts.card, ∏ j ∈ Finset.Icc 1 (row p i),
    ((csp p i j : ℚ) / (hook p i j : ℚ))

/-- `∑_{λ ⊢ n} ∏_{□ ∈ λ} c_sp(□)^2/h(□)^2`. -/
def S (n : ℕ) : ℚ := ∑ p : Nat.Partition n, ratioProd p ^ 2

theorem main :
    (∀ n : ℕ, S n =
      ((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card) ∧
    (∀ n : ℕ,
      (((Finset.univ : Finset (Nat.Partition n)).filter (fun p => ∀ x ∈ p.parts, Odd x)).card : ℚ) =
        S (2 * n)) := by
  sorry

end OMA.S_mo_252688
