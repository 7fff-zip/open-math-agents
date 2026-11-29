import OMAReductions.R_oeis_a131614_R1
import Mathlib
/-!
# A131614, step `oeis-a131614.R1.H1` (40000 ≤ k ≤ 10^9): classes fixed by the last digits of `3^k`
The multiplicative order of `3` modulo `10^3` is `100` and modulo `10^4` is `500`, so the last three
(four) digits of `3^k` depend only on `k mod 100` (`k mod 500`).
* `H1`: the 28 classes modulo `100` whose last three digits of `3^k` contain an `8`;
* `H2`: the further 36 classes modulo `500` whose last four digits contain an `8`;
* `H3`: the remaining classes (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a131614_R1_H1_R1

/-- An `8` among the last three digits. -/
def H1 : Prop := ∀ k : ℕ, 40000 ≤ k → k ≤ 10 ^ 9 →
  k % 100 ∈ ([4, 7, 9, 18, 23, 24, 27, 29, 32, 38, 40, 44, 47, 49, 58, 62, 64, 65, 67, 69, 70, 78, 79, 81, 84, 87, 89, 98] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

/-- An `8` among the last four digits (and not among the last three). -/
def H2 : Prop := ∀ k : ℕ, 40000 ≤ k → k ≤ 10 ^ 9 →
  k % 500 ∈ ([15, 26, 45, 82, 97, 102, 106, 108, 116, 150, 154, 191, 196, 203, 214, 220, 228, 241, 251, 253, 255, 299, 301, 305, 317, 330, 339, 352, 363, 372, 400, 413, 434, 457, 488, 495] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

/-- No `8` among the last four digits. -/
def H3 : Prop := ∀ k : ℕ, 40000 ≤ k → k ≤ 10 ^ 9 →
  k % 100 ∉ ([4, 7, 9, 18, 23, 24, 27, 29, 32, 38, 40, 44, 47, 49, 58, 62, 64, 65, 67, 69, 70, 78, 79, 81, 84, 87, 89, 98] : List ℕ) →
  k % 500 ∉ ([15, 26, 45, 82, 97, 102, 106, 108, 116, 150, 154, 191, 196, 203, 214, 220, 228, 241, 251, 253, 255, 299, 301, 305, 317, 330, 339, 352, 363, 372, 400, 413, 434, 457, 488, 495] : List ℕ) →
  8 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a131614_R1.H1 := by
  intro h1 h2 h3 k hk1 hk2
  by_cases c1 : k % 100 ∈ ([4, 7, 9, 18, 23, 24, 27, 29, 32, 38, 40, 44, 47, 49, 58, 62, 64, 65, 67, 69, 70, 78, 79, 81, 84, 87, 89, 98] : List ℕ)
  · exact h1 k hk1 hk2 c1
  by_cases c2 : k % 500 ∈ ([15, 26, 45, 82, 97, 102, 106, 108, 116, 150, 154, 191, 196, 203, 214, 220, 228, 241, 251, 253, 255, 299, 301, 305, 317, 330, 339, 352, 363, 372, 400, 413, 434, 457, 488, 495] : List ℕ)
  · exact h2 k hk1 hk2 c2
  exact h3 k hk1 hk2 c1 c2

end OMA.R_oeis_a131614_R1_H1_R1
