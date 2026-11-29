import OMAReductions.R_oeis_a185023_R1
import Mathlib

/-!
# A185023, step `oeis-a185023.R1.H2`: the residue classes of small stopping time

The map is `f(n) = n/3`, `(4n - 1)/3` or `(4n + 1)/3` by `n mod 3`. The step asks, for
`n ≥ 256` with `3 ∤ n` (and `n ≡ 3, 5 mod 8`, `n` with an injective orbit), for some `k > 0` with
`(4n + 1)^s < 3^k n^s`, where `s` counts the first `k` iterates not divisible by `3`.

Writing `n = 3^j q + r`, the residues mod `3` of the first `j` iterates depend only on `r`, so `s`
is a constant on each class modulo `3^j`; since `(4n + 1)/n ≤ 1025/256` for `n ≥ 256`, the
inequality holds as soon as `1025^s < 3^k 256^s`. The first such `k` (the stopping time) sorts the
classes:

* `H1`: stopping time `2`, the classes `n ≡ 2, 7 (mod 9)`;
* `H2`: stopping time `3`, 4 classes modulo `27`;
* `H3`: stopping time `4`, 8 classes modulo `81`;
* `H4`: all other `n`, the open core.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a185023_R1_H2_R1

/-- Stopping time `2`: classes modulo `9`. -/
def H1 : Prop := ∀ n : ℕ, 256 ≤ n → (n % 8 = 3 ∨ n % 8 = 5) → n % 3 ≠ 0 →
    Function.Injective (fun i : ℕ => OMA.S_oeis_a185023.f^[i] n) →
    n % 9 ∈ ([2, 7] : List ℕ) →
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s

/-- Stopping time `3`: classes modulo `27`. -/
def H2 : Prop := ∀ n : ℕ, 256 ≤ n → (n % 8 = 3 ∨ n % 8 = 5) → n % 3 ≠ 0 →
    Function.Injective (fun i : ℕ => OMA.S_oeis_a185023.f^[i] n) →
    n % 27 ∈ ([5, 8, 19, 22] : List ℕ) →
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s

/-- Stopping time `4`: classes modulo `81`. -/
def H3 : Prop := ∀ n : ℕ, 256 ≤ n → (n % 8 = 3 ∨ n % 8 = 5) → n % 3 ≠ 0 →
    Function.Injective (fun i : ℕ => OMA.S_oeis_a185023.f^[i] n) →
    n % 81 ∈ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ) →
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s

/-- Stopping time above `4`. -/
def H4 : Prop := ∀ n : ℕ, 256 ≤ n → (n % 8 = 3 ∨ n % 8 = 5) → n % 3 ≠ 0 →
    Function.Injective (fun i : ℕ => OMA.S_oeis_a185023.f^[i] n) →
    n % 9 ∉ ([2, 7] : List ℕ) →
    n % 27 ∉ ([5, 8, 19, 22] : List ℕ) →
    n % 81 ∉ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ) →
    ∃ k : ℕ, 0 < k ∧
      let s := ∑ i ∈ Finset.range k, if OMA.S_oeis_a185023.f^[i] n % 3 = 0 then 0 else 1
      (4 * n + 1) ^ s < 3 ^ k * n ^ s

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a185023_R1.H2 := by
  intro h1 h2 h3 h4 n hn h8 h3n hinj
  by_cases c1 : n % 9 ∈ ([2, 7] : List ℕ)
  · exact h1 n hn h8 h3n hinj c1
  by_cases c2 : n % 27 ∈ ([5, 8, 19, 22] : List ℕ)
  · exact h2 n hn h8 h3n hinj c2
  by_cases c3 : n % 81 ∈ ([4, 14, 26, 37, 44, 55, 67, 77] : List ℕ)
  · exact h3 n hn h8 h3n hinj c3
  exact h4 n hn h8 h3n hinj c1 c2 c3

end OMA.R_oeis_a185023_R1_H2_R1
