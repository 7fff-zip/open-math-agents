import OMAReductions.R_Erdos1135_erdos_1135_R2
import Mathlib

/-!
# Step `Erdos1135.erdos_1135.R2.H1`: the classes of small stopping time

For `n > 2048`, `n ≡ 3 (mod 4)` the step asks for `k` with `(n - 2 + 2s) 3^(6s) < (n - 2) 2^(6k)`,
`s` the number of odd values among the first `k` iterates of `T(n) = n/2` or `(3n + 1)/2`.
For `n = 2^j q + r` the parities of the first `j` iterates are fixed by `r`, so `s` is a constant
`a` on the class, and the inequality holds for all `n > 2048` once
`(2046 + 2a) 3^(6a) < 2046 · 2^(6j)` (roughly `3^a < 2^j`, i.e. the stopping time of the class is
at most `j`). Sorting the classes by that first `j`:

* `H1`: `j = 4`, the class `n ≡ 3 (mod 16)`;
* `H2`: `j = 5`, the classes `n ≡ 11, 23 (mod 32)`;
* `H3`: `j = 7, 8`, 13 classes modulo `256`;
* `H4`: all other `n ≡ 3 (mod 4)`, the open core.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R2

open Finset

/-- Stopping time `4`. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 4 = 3 → n % 16 ∈ ([3] : List ℕ) → ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6

/-- Stopping time `5`. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 4 = 3 → n % 32 ∈ ([11, 23] : List ℕ) → ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6

/-- Stopping time `7` or `8`. -/
def H3 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 4 = 3 →
    n % 256 ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) → ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6

/-- Stopping time above `8`. -/
def H4 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 4 = 3 → n % 16 ∉ ([3] : List ℕ) → n % 32 ∉ ([11, 23] : List ℕ) →
    n % 256 ∉ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ) → ∃ k : ℕ,
    let s := ((range k).filter fun i => T^[i] n % 2 = 1).card
    (n - 2 + 2 * s) * (3 ^ s) ^ 6 < (n - 2) * (2 ^ k) ^ 6

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1135_erdos_1135_R2.H1 := by
  intro h1 h2 h3 h4 n hn h4n
  by_cases c1 : n % 16 ∈ ([3] : List ℕ)
  · exact h1 n hn h4n c1
  by_cases c2 : n % 32 ∈ ([11, 23] : List ℕ)
  · exact h2 n hn h4n c2
  by_cases c3 : n % 256 ∈ ([7, 15, 39, 59, 79, 95, 123, 135, 143, 175, 187, 199, 219] : List ℕ)
  · exact h3 n hn h4n c3
  exact h4 n hn h4n c1 c2 c3

end OMA.R_Erdos1135_erdos_1135_R2_H1_R2
