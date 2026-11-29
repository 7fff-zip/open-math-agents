import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

/-!
# Binary exponent divisible by 8: the case `a = 8 mod 16`

The target is the branch `8 ∣ a` of the fixed-ternary-exponent bound (pull request 54214), which
allows `a = 8 mod 16`, `a = 16 mod 32` and `128 ∣ a`. For `a = 8 mod 16` the layer method of the
branches `a = 4 mod 8` (pull request 66130), `a` odd (pull request 78853) and `a = 2 mod 4` (pull
request 79162) applies, and that case is split into multiplicity and size of the prime factors of
`a / 8`. The other two cases are kept as they are.

H1 (multiplicity) asks that `a / 8` have at most `2 * W 3 (2 ^ a + 1)` prime factors, counted with
repetition, for every `a = 8 mod 16` prime to 3 satisfying the three budget hypotheses. A proof is
ready and will be filed once this reduction is merged. In outline, with `m = a / 8`: a layer
`(y ^ t + 1) / (y + 1)`, `y = 256 ^ D`, with no 3 in its closure needs a leaf `2 ^ k - 1` with
`k = 8 * D + 1` or `k = 8 * D + 2` (budgets, Graham's telescoping, distinct leaves). The second
exponent is even; for `D = 1 mod 3` the first is divisible by 3, so `7 ∣ 2 ^ (8 * D + 1) - 1`. Two
prime factors different from 3 always contain a consecutive product that is `1 mod 3`, and
`257 ∣ 256 ^ u + 1` costs a 3 because `3 ∣ 258`.

Why not the other cases: with `a = 2 ^ v * m` the first exponent is `2 ^ v * D + 1`. It is divisible
by 3 for `D = 1 mod 3` exactly when `v` is odd. For `v = 4` the forced factor is 17 for
`D = 1 mod 17`, which needs blocks of sixteen prime factors, and for `128 ∣ a` the exponent `v` is
unbounded and enters the count itself.

H2 (size) asks, at fixed `e`, for a bound on the individual primes dividing `a / 8` when
`a = 8 mod 16`. H3 is the target restricted to `a = 16 mod 32` or `128 ∣ a`. Both follow from the
target, and with H1 they give it.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ a e : ℕ, a % 16 = 8 → ¬ 3 ∣ a →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) →
    (a / 8).primeFactorsList.length ≤ 2 * W 3 (2 ^ a + 1)

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 16 = 8 → ¬ 3 ∣ a → ¬ 7 ∣ a →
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
    ∀ p, p.Prime → p ∣ a / 8 → p ≤ B

def H3 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → 8 ∣ a → (a % 32 = 16 ∨ 128 ∣ a) →
    (a % 32 = 16 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 ∧ ¬ 3 ∣ a ∧ ¬ 5 ∣ a ∧ ¬ 7 ∣ a) →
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
    a ≤ B

theorem product_bound (P : ℕ) (L : List ℕ) (h : ∀ p ∈ L, p ≤ P) :
    L.prod ≤ P ^ L.length := by
  induction L with
  | nil => simp
  | cons p t ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1.H4 := by
  intro budget sizes rest W mul two three shift e
  obtain ⟨P, sizes⟩ := sizes W mul two three shift e
  obtain ⟨Q, rest⟩ := rest W mul two three shift e
  refine ⟨max (8 * (max 1 P) ^ (2 * e)) Q, ?_⟩
  intro a he h8 tri c16 c32 sieveE sieveA twos threes simple
  by_cases h16 : a % 16 = 8
  · obtain ⟨n3, n7⟩ := c16 h16
    have small := sizes a he h16 n3 n7 sieveE sieveA twos threes simple
    have count := budget W mul two three shift a e h16 n3 twos threes simple
    have length : (a / 8).primeFactorsList.length ≤ 2 * e := by omega
    have pos : a / 8 ≠ 0 := by omega
    have bnd := product_bound (max 1 P) (a / 8).primeFactorsList (fun p hp =>
      (small p (Nat.prime_of_mem_primeFactorsList hp)
        (Nat.dvd_of_mem_primeFactorsList hp)).trans (le_max_right _ _))
    rw [Nat.prod_primeFactorsList pos] at bnd
    have power := Nat.pow_le_pow_right (show 0 < max 1 P by omega) length
    have full := Nat.mul_le_mul_left 8 (bnd.trans power)
    have eq : 8 * (a / 8) = a := by omega
    rw [eq] at full
    exact full.trans (le_max_left _ _)
  · have tri' : a % 32 = 16 ∨ 128 ∣ a := by
      rcases tri with h | h | h
      · exact absurd h h16
      · exact Or.inl h
      · exact Or.inr h
    exact (rest a he h8 tri' c32 sieveE sieveA twos threes simple).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H4_R1
