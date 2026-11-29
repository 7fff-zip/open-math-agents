import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# Binary exponent `2 mod 4`: multiplicity and size of the prime factors of `a / 2`

The target is the branch `a = 2 mod 4` of the fixed-ternary-exponent bound (pull request 54214).
As in the branches `a = 4 mod 8` (pull request 66130) and `a` odd (pull request 78853), it is split
into a multiplicity estimate and a size estimate for the prime factors of `a / 2`. This is a second
reduction of the step: the reduction of pull request 76573 splits it by sieves on the exponents
instead, and the two can be combined.

H1 (multiplicity) asks that `a / 2` have at most `3 * W 3 (2 ^ a + 1)` prime factors, counted
with repetition, for every `a = 2 mod 4` satisfying the three budget hypotheses. It needs none of
the other hypotheses. A proof is ready and will be filed once this reduction is merged; in outline,
with `m = a / 2`:

* `cv n = 2 ^ W 2 n * 3 ^ W 3 n` satisfies `cv n ≥ n`, and the budgets give
  `cv (4 ^ m + 1) < 2 ^ (a + 1)`, so every factor `G` of `4 ^ m + 1` has `cv G < 2 * G`.
* A layer `G = (y ^ t + 1) / (y + 1)`, `y = 4 ^ D`, `D ∣ D * t ∣ m`, lies strictly between
  `y ^ (t - 1) / 2` and `y ^ (t - 1)`. If no 3 occurs in its closure then `cv G = y ^ (t - 1)`,
  every prime of the closure exceeds `y`, and Graham's telescoping bounds the growth by the product
  of `(q + 1) / (q - 1)` over the leaves `q = 2 ^ k - 1` of the closure, which are distinct.
  This forces a leaf with `k = 2 * D + 1` or `k = 2 * D + 2`.
* `2 * D + 2` is even, so `3 ∣ 2 ^ (2 * D + 2) - 1`; for `D = 1 mod 3` we have `3 ∣ 2 * D + 1` and
  `7 ∣ 2 ^ (2 * D + 1) - 1`. So a layer over a base `D = 1 mod 3`, `D > 1`, contains a 3.
* Among any two prime factors different from 3 some consecutive product is `1 mod 3`. This gives a
  chain of divisors `1 mod 3` of the part of `m` prime to 3, gaining at most two prime factors per
  step, and each step after the first costs a 3; `5 ∣ 4 ^ u + 1` costs `W 3 5 = 1`.
* `9 ∤ m`: otherwise `5 * 37 ∣ 4 ^ 9 + 1 ∣ 4 ^ m + 1`, and 5 occurs twice (`37 + 1 = 2 * 19`,
  `19 + 1 = 4 * 5`).

H2 (size) keeps every hypothesis of the target and asks only for a bound, at fixed `e`, on the
individual primes dividing `a / 2`. It is the remaining finiteness question: it follows from the
target, and with H1 it gives the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R2

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ a e : ℕ, a % 4 = 2 →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) →
    (a / 2).primeFactorsList.length ≤ 3 * W 3 (2 ^ a + 1)

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 4 = 2 →
    5 ∣ 2 ^ a + 1 → e % 4 ≠ 2 →
    ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 9 ∣ a → ¬ 11 ∣ a → ¬ 13 ∣ a →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) →
    ∀ p, p.Prime → p ∣ a / 2 → p ≤ B

theorem product_bound (P : ℕ) (L : List ℕ) (h : ∀ p ∈ L, p ≤ P) :
    L.prod ≤ P ^ L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H2 := by
  intro budget sizes W mul two three shift e
  obtain ⟨P, sizes⟩ := sizes W mul two three shift e
  refine ⟨2 * (max 1 P) ^ (3 * e), ?_⟩
  intro a he ha h5 he4 n5 n7 n9 n11 n13 sieveE sieveA twos threes simple
  have small := sizes a he ha h5 he4 n5 n7 n9 n11 n13 sieveE sieveA twos threes simple
  have count := budget W mul two three shift a e ha twos threes simple
  have length : (a / 2).primeFactorsList.length ≤ 3 * e := by omega
  have pos : a / 2 ≠ 0 := by omega
  have bnd := product_bound (max 1 P) (a / 2).primeFactorsList (fun p hp =>
    (small p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)).trans (le_max_right _ _))
  rw [Nat.prod_primeFactorsList pos] at bnd
  have power := Nat.pow_le_pow_right (show 0 < max 1 P by omega) length
  have full := Nat.mul_le_mul_left 2 (bnd.trans power)
  have eq : 2 * (a / 2) = a := by omega
  simpa only [eq] using full

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R2
