import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1

/-!
# Structural decomposition of high-valuation 257-suppliers in the repeated-257 branch

We decompose the uniform valuation bound `∀ r ∈ U, (r + 1).factorization 257 ≤ V`
by proving unconditionally:
1. None of the fixed primes `19, 31, 223, 607, 991` divides `2^a + 1` (for `a % 16 = 8`)
   or `257^e + 1` (for `1024 ∣ e`).
2. Exact allocation coupling (`607 ∈ U ↔ 19 ∣ v` in the 607-branch; `991 ∈ U ↔ 31 ∣ v`
   in the 991-branch), clean stripping of `607` or `991` from both the global and dyadic
   equations, and the exact companion balance on `Vc = T \ W`.
3. Exact 2-adic and 257-adic budgets, exact dyadic-index identity
   `a - i + u = Nat.log 2 (257^j * v)`, tightened abundance gap
   `4194304 * (257^j * v) < D * 2^(a - i + u)`, and a least-prime sieve up to `16384`.
4. Exact squarefree seed factorizations `2^a + 1 = 257 * ∏ roots(W)` and
   `257^e + 1 = 2 * ∏ roots(Vc)`, plus the cofactor factorization `r + 1 = 2^s * 257^k * q`
   with `528391 ≤ r`, `Odd (s + k)`, `Squarefree q`, `q % 3 = 1` for every `r ∈ W` with `2 ≤ k`.
5. Forest dichotomy for `2 ≤ k`: root suppliers (`r ∣ 2^a + 1`) satisfy `s = 1`, `Even k`,
   `q % 24 = 1`, `(q = 1 → 4 ≤ k)`, and `16 * t ∣ r - 1` for a prime `t ≥ 61` dividing `a / 8`;
   internal suppliers (`¬ r ∣ 2^a + 1`) have a unique parent in `W` and an explicit strictly
   increasing prime chain in `W` up to a root dividing `2^a + 1`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H1.R1.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H1.R1.H3
-- Credit: @OjusSinghal

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H3_R1

open Finset

/-- Bound `v_257(r + 1)` for root suppliers (`r ∣ 2^a + 1`, `2 ≤ v_257(r + 1)`) in the 607-branch. -/
def H1 : Prop :=
  ∃ V : ℕ, ∀ (a e i j u v r : ℕ) (T W : Finset ℕ),
    let Vc := T \ W
    let s := (r + 1).factorization 2
    let k := (r + 1).factorization 257
    let q := (r + 1) / (2 ^ s * 257 ^ k)
    a % 16 = 8 → W ⊆ T → 488 ≤ a → ¬ 257 ∣ a → (∀ t : ℕ, t.Prime → t ∣ a / 8 → 61 ≤ t) →
    0 < e → 1024 ∣ e → 8 * j ≤ a → 178 ≤ j → j ≤ e → u ≤ i → i ≤ a →
    e = 1 + ∑ z ∈ T, (z + 1).factorization 257 →
    j = 1 + ∑ z ∈ W, (z + 1).factorization 257 →
    e - j = ∑ z ∈ Vc, (z + 1).factorization 257 →
    i = u + ∑ z ∈ W, (z + 1).factorization 2 →
    a - i = (23 - u) + ∑ z ∈ Vc, (z + 1).factorization 2 →
    a - i + u = Nat.log 2 (257 ^ j * v) →
    4194304 * (257 ^ j * v) < 4196191 * 2 ^ (a - i + u) →
    (∀ z ∈ T, 3967 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1) →
    (∀ z ∈ T, (∀ t ∈ T, z ≤ t) → z < 16384 → z ∈ ([3967, 4111, 8191] : List ℕ)) →
    (u, v) ∈ ([(0, 1), (10, 607), (8, 223), (5, 31), (18, 607 * 223),
      (15, 607 * 31), (13, 223 * 31), (23, 4196191)] : List (ℕ × ℕ)) →
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * 4196191 * (∏ z ∈ T, z) →
    (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z) →
    (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (4196191 / v) * (∏ z ∈ Vc, z) →
    2 ^ a + 1 = 257 * ∏ z ∈ W.filter (· ∣ 2 ^ a + 1), z →
    257 ^ e + 1 = 2 * ∏ z ∈ Vc.filter (· ∣ 257 ^ e + 1), z →
    r ∈ W → 528391 ≤ r → 2 ≤ k → r ∣ 2 ^ a + 1 →
    s = 1 → Even k → r + 1 = 2 * 257 ^ k * q → Squarefree q → q % 24 = 1 →
    q ∣ v * ∏ z ∈ W, z → (q = 1 → 4 ≤ k) → (∀ z ∈ W, ¬ r ∣ z + 1) →
    (∃ t : ℕ, t.Prime ∧ 61 ≤ t ∧ t ∣ a / 8 ∧ 16 * t ∣ r - 1) →
    k ≤ V

/-- Bound `v_257(r + 1)` for internal-node suppliers (`¬ r ∣ 2^a + 1`, `2 ≤ v_257(r + 1)`) in the 607-branch. -/
def H2 : Prop :=
  ∃ V : ℕ, ∀ (a e i j u v r : ℕ) (T W : Finset ℕ),
    let Vc := T \ W
    let s := (r + 1).factorization 2
    let k := (r + 1).factorization 257
    let q := (r + 1) / (2 ^ s * 257 ^ k)
    a % 16 = 8 → W ⊆ T → 488 ≤ a → ¬ 257 ∣ a → (∀ t : ℕ, t.Prime → t ∣ a / 8 → 61 ≤ t) →
    0 < e → 1024 ∣ e → 8 * j ≤ a → 178 ≤ j → j ≤ e → u ≤ i → i ≤ a →
    e = 1 + ∑ z ∈ T, (z + 1).factorization 257 →
    j = 1 + ∑ z ∈ W, (z + 1).factorization 257 →
    e - j = ∑ z ∈ Vc, (z + 1).factorization 257 →
    i = u + ∑ z ∈ W, (z + 1).factorization 2 →
    a - i = (23 - u) + ∑ z ∈ Vc, (z + 1).factorization 2 →
    a - i + u = Nat.log 2 (257 ^ j * v) →
    4194304 * (257 ^ j * v) < 4196191 * 2 ^ (a - i + u) →
    (∀ z ∈ T, 3967 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1) →
    (∀ z ∈ T, (∀ t ∈ T, z ≤ t) → z < 16384 → z ∈ ([3967, 4111, 8191] : List ℕ)) →
    (u, v) ∈ ([(0, 1), (10, 607), (8, 223), (5, 31), (18, 607 * 223),
      (15, 607 * 31), (13, 223 * 31), (23, 4196191)] : List (ℕ × ℕ)) →
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * 4196191 * (∏ z ∈ T, z) →
    (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z) →
    (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (4196191 / v) * (∏ z ∈ Vc, z) →
    2 ^ a + 1 = 257 * ∏ z ∈ W.filter (· ∣ 2 ^ a + 1), z →
    257 ^ e + 1 = 2 * ∏ z ∈ Vc.filter (· ∣ 257 ^ e + 1), z →
    r ∈ W → 528391 ≤ r → 2 ≤ k → ¬ r ∣ 2 ^ a + 1 →
    1 ≤ s → Odd (s + k) → r + 1 = 2 ^ s * 257 ^ k * q → Squarefree q → q % 3 = 1 →
    q ∣ v * ∏ z ∈ W, z → (∃! p, p ∈ W ∧ r ∣ p + 1) →
    (∃ (m : ℕ) (c : ℕ → ℕ), 1 ≤ m ∧ c 0 = r ∧ (∀ t ≤ m, c t ∈ W) ∧
      (∀ t < m, c t ∣ c (t + 1) + 1) ∧ c m ∣ 2 ^ a + 1 ∧ 2 ^ m * (r - 1) ≤ c m - 1 ∧
      (c m + 1).factorization 2 = 1 ∧ Even ((c m + 1).factorization 257) ∧
      ∃ t : ℕ, t.Prime ∧ 61 ≤ t ∧ t ∣ a / 8 ∧ 16 * t ∣ c m - 1) →
    k ≤ V

/-- Bound `v_257(r + 1)` for root suppliers (`r ∣ 2^a + 1`, `2 ≤ v_257(r + 1)`) in the 991-branch. -/
def H3 : Prop :=
  ∃ V : ℕ, ∀ (a e i j u v r : ℕ) (T W : Finset ℕ),
    let Vc := T \ W
    let s := (r + 1).factorization 2
    let k := (r + 1).factorization 257
    let q := (r + 1) / (2 ^ s * 257 ^ k)
    a % 16 = 8 → W ⊆ T → 488 ≤ a → ¬ 257 ∣ a → (∀ t : ℕ, t.Prime → t ∣ a / 8 → 61 ≤ t) →
    0 < e → 1024 ∣ e → 8 * j ≤ a → 178 ≤ j → j ≤ e → u ≤ i → i ≤ a →
    e = 1 + ∑ z ∈ T, (z + 1).factorization 257 →
    j = 1 + ∑ z ∈ W, (z + 1).factorization 257 →
    e - j = ∑ z ∈ Vc, (z + 1).factorization 257 →
    i = u + ∑ z ∈ W, (z + 1).factorization 2 →
    a - i = (23 - u) + ∑ z ∈ Vc, (z + 1).factorization 2 →
    a - i + u = Nat.log 2 (257 ^ j * v) →
    4194304 * (257 ^ j * v) < 4198867 * 2 ^ (a - i + u) →
    (∀ z ∈ T, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1) →
    (∀ z ∈ T, (∀ t ∈ T, z ≤ t) → z < 16384 → z ∈ ([1783, 4111, 7927, 8191] : List ℕ)) →
    (u, v) ∈ ([(0, 1), (5, 19), (8, 223), (10, 991), (13, 19 * 223),
      (15, 19 * 991), (18, 223 * 991), (23, 4198867)] : List (ℕ × ℕ)) →
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * 4198867 * (∏ z ∈ T, z) →
    (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z) →
    (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (4198867 / v) * (∏ z ∈ Vc, z) →
    2 ^ a + 1 = 257 * ∏ z ∈ W.filter (· ∣ 2 ^ a + 1), z →
    257 ^ e + 1 = 2 * ∏ z ∈ Vc.filter (· ∣ 257 ^ e + 1), z →
    r ∈ W → 528391 ≤ r → 2 ≤ k → r ∣ 2 ^ a + 1 →
    s = 1 → Even k → r + 1 = 2 * 257 ^ k * q → Squarefree q → q % 24 = 1 →
    q ∣ v * ∏ z ∈ W, z → (q = 1 → 4 ≤ k) → (∀ z ∈ W, ¬ r ∣ z + 1) →
    (∃ t : ℕ, t.Prime ∧ 61 ≤ t ∧ t ∣ a / 8 ∧ 16 * t ∣ r - 1) →
    k ≤ V

/-- Bound `v_257(r + 1)` for internal-node suppliers (`¬ r ∣ 2^a + 1`, `2 ≤ v_257(r + 1)`) in the 991-branch. -/
def H4 : Prop :=
  ∃ V : ℕ, ∀ (a e i j u v r : ℕ) (T W : Finset ℕ),
    let Vc := T \ W
    let s := (r + 1).factorization 2
    let k := (r + 1).factorization 257
    let q := (r + 1) / (2 ^ s * 257 ^ k)
    a % 16 = 8 → W ⊆ T → 488 ≤ a → ¬ 257 ∣ a → (∀ t : ℕ, t.Prime → t ∣ a / 8 → 61 ≤ t) →
    0 < e → 1024 ∣ e → 8 * j ≤ a → 178 ≤ j → j ≤ e → u ≤ i → i ≤ a →
    e = 1 + ∑ z ∈ T, (z + 1).factorization 257 →
    j = 1 + ∑ z ∈ W, (z + 1).factorization 257 →
    e - j = ∑ z ∈ Vc, (z + 1).factorization 257 →
    i = u + ∑ z ∈ W, (z + 1).factorization 2 →
    a - i = (23 - u) + ∑ z ∈ Vc, (z + 1).factorization 2 →
    a - i + u = Nat.log 2 (257 ^ j * v) →
    4194304 * (257 ^ j * v) < 4198867 * 2 ^ (a - i + u) →
    (∀ z ∈ T, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1) →
    (∀ z ∈ T, (∀ t ∈ T, z ≤ t) → z < 16384 → z ∈ ([1783, 4111, 7927, 8191] : List ℕ)) →
    (u, v) ∈ ([(0, 1), (5, 19), (8, 223), (10, 991), (13, 19 * 223),
      (15, 19 * 991), (18, 223 * 991), (23, 4198867)] : List (ℕ × ℕ)) →
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * 4198867 * (∏ z ∈ T, z) →
    (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z) →
    (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (4198867 / v) * (∏ z ∈ Vc, z) →
    2 ^ a + 1 = 257 * ∏ z ∈ W.filter (· ∣ 2 ^ a + 1), z →
    257 ^ e + 1 = 2 * ∏ z ∈ Vc.filter (· ∣ 257 ^ e + 1), z →
    r ∈ W → 528391 ≤ r → 2 ≤ k → ¬ r ∣ 2 ^ a + 1 →
    1 ≤ s → Odd (s + k) → r + 1 = 2 ^ s * 257 ^ k * q → Squarefree q → q % 3 = 1 →
    q ∣ v * ∏ z ∈ W, z → (∃! p, p ∈ W ∧ r ∣ p + 1) →
    (∃ (m : ℕ) (c : ℕ → ℕ), 1 ≤ m ∧ c 0 = r ∧ (∀ t ≤ m, c t ∈ W) ∧
      (∀ t < m, c t ∣ c (t + 1) + 1) ∧ c m ∣ 2 ^ a + 1 ∧ 2 ^ m * (r - 1) ≤ c m - 1 ∧
      (c m + 1).factorization 2 = 1 ∧ Even ((c m + 1).factorization 257) ∧
      ∃ t : ℕ, t.Prime ∧ 61 ≤ t ∧ t ∣ a / 8 ∧ 16 * t ∣ c m - 1) →
    k ≤ V

section

/- ### Part 1: Non-divisibility of `2^a + 1` and `257^e + 1` by fixed primes -/

private theorem factorization_mul3 {a b c p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * b * c).factorization p = a.factorization p + b.factorization p + c.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero ha hb) hc, Nat.factorization_mul ha hb]
  simp [Finsupp.add_apply]

private theorem factorization_mul4 {a b c d p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (a * b * c * d).factorization p =
      a.factorization p + b.factorization p + c.factorization p + d.factorization p := by
  rw [Nat.factorization_mul (mul_ne_zero (mul_ne_zero ha hb) hc) hd, Finsupp.add_apply,
    factorization_mul3 ha hb hc]

private theorem not_dvd_pow_add_one {b n p m k : ℕ} (hp2 : 2 < p)
    (hm : m ∣ n) (hk : Odd k) (h1 : ((b : ZMod p) ^ m) ^ k = 1) :
    ¬ p ∣ b ^ n + 1 := by
  intro hd
  have h0 : ((b ^ n + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hneg : (b : ZMod p) ^ n = -1 := eq_neg_of_add_eq_zero_left h0
  obtain ⟨t, rfl⟩ := hm
  have hpow1 : ((b : ZMod p) ^ (m * t)) ^ k = 1 := by
    rw [pow_mul, ← pow_mul, mul_comm t k, pow_mul, h1, one_pow]
  have hpow2 : ((b : ZMod p) ^ (m * t)) ^ k = -1 := by
    rw [hneg, hk.neg_one_pow]
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    have : (1 : ZMod p) = -1 := hpow1.symm.trans hpow2
    have hadd : (1 : ZMod p) + 1 = 0 := by rw [← add_neg_cancel (1 : ZMod p), ← this]
    rw [show ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 by norm_num]
    exact hadd
  have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  have := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

private theorem fixed_not_dvd_two_pow {a : ℕ} (ha : a % 16 = 8) :
    ¬ 19 ∣ 2 ^ a + 1 ∧ ¬ 31 ∣ 2 ^ a + 1 ∧ ¬ 223 ∣ 2 ^ a + 1 ∧
      ¬ 607 ∣ 2 ^ a + 1 ∧ ¬ 991 ∣ 2 ^ a + 1 := by
  have h8 : 8 ∣ a := ⟨a / 8, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_dvd_pow_add_one (m := 8) (k := 9) (by decide) h8 ⟨4, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 1) (k := 5) (by decide) (one_dvd a) ⟨2, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 1) (k := 37) (by decide) (one_dvd a) ⟨18, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 1) (k := 303) (by decide) (one_dvd a) ⟨151, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 1) (k := 495) (by decide) (one_dvd a) ⟨247, rfl⟩ (by decide +kernel)

private theorem fixed_not_dvd_257_pow {e : ℕ} (he : 1024 ∣ e) :
    ¬ 19 ∣ 257 ^ e + 1 ∧ ¬ 31 ∣ 257 ^ e + 1 ∧ ¬ 223 ∣ 257 ^ e + 1 ∧
      ¬ 607 ∣ 257 ^ e + 1 ∧ ¬ 991 ∣ 257 ^ e + 1 := by
  have h2 : 2 ∣ e := dvd_trans (by decide : 2 ∣ 1024) he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact not_dvd_pow_add_one (m := 2) (k := 9) (by decide) h2 ⟨4, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 2) (k := 15) (by decide) h2 ⟨7, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 2) (k := 37) (by decide) h2 ⟨18, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 2) (k := 303) (by decide) h2 ⟨151, rfl⟩ (by decide +kernel)
  · exact not_dvd_pow_add_one (m := 2) (k := 99) (by decide) h2 ⟨49, rfl⟩ (by decide +kernel)

/- ### Part 2: Stripping 607/991, allocation coupling, companion balance, and budgets -/

private theorem mem_U_iff_dvd_v {a e i j u v p₀ s₀ : ℕ} {R U : Finset ℕ}
    (hUR : U ⊆ R) (hp₀R : p₀ ∈ R) (hp₀1 : p₀ + 1 = 32 * s₀)
    (hs₀p : s₀.Prime) (hs₀lt : s₀ < 607) (hs₀n2 : s₀ ≠ 2) (hs₀n257 : s₀ ≠ 257)
    (hs₀nsq : ¬ s₀ ^ 2 ∣ 131347)
    (hgood : ∀ z ∈ R, 607 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1)
    (hna : ¬ s₀ ∣ 2 ^ a + 1)
    (hglob : (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 18 * (∏ z ∈ R, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * 131347 * (∏ z ∈ R, z))
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ U, (z + 1)) =
      2 ^ i * 257 ^ j * v * (∏ z ∈ U, z)) :
    p₀ ∈ U ↔ s₀ ∣ v := by
  have hcoR : ∀ S : Finset ℕ, S ⊆ R → Nat.Coprime s₀ (∏ z ∈ S, z) := by
    intro S hSR
    refine Nat.coprime_prod_right_iff.mpr fun z hz => ?_
    exact (Nat.coprime_primes hs₀p (hgood z (hSR hz)).2.1).mpr (by have := (hgood z (hSR hz)).1; omega)
  have hco2 : Nat.Coprime s₀ 2 := (Nat.coprime_primes hs₀p Nat.prime_two).mpr hs₀n2
  have hco257 : Nat.Coprime s₀ 257 :=
    (Nat.coprime_primes hs₀p (by norm_num : Nat.Prime 257)).mpr hs₀n257
  constructor
  · intro hp₀U
    have hd1 : s₀ ∣ ∏ z ∈ U, (z + 1) :=
      (show s₀ ∣ p₀ + 1 from ⟨32, by omega⟩).trans (Finset.dvd_prod_of_mem (fun z => z + 1) hp₀U)
    have hd2 : s₀ ∣ 2 ^ i * 257 ^ j * v * (∏ z ∈ U, z) := by
      rw [← hdyad]
      exact hd1.mul_left _
    have hcoL : Nat.Coprime s₀ (2 ^ i * 257 ^ j) := (hco2.pow_right i).mul_right (hco257.pow_right j)
    have hd3 : s₀ ∣ v * (∏ z ∈ U, z) := by
      rw [mul_assoc] at hd2
      exact hcoL.dvd_of_dvd_mul_left hd2
    exact (hcoR U hUR).dvd_of_dvd_mul_right hd3
  · intro hdv
    by_contra hp₀nU
    have hdU : s₀ ∣ (2 ^ a + 1) * 2 ^ u * (∏ z ∈ U, (z + 1)) := by
      rw [hdyad]
      exact (hdv.mul_left _).mul_right _
    have hdU' : s₀ ∣ ∏ z ∈ U, (z + 1) := by
      have hcoA : Nat.Coprime s₀ ((2 ^ a + 1) * 2 ^ u) :=
        (hs₀p.coprime_iff_not_dvd.mpr hna).mul_right (hco2.pow_right u)
      exact hcoA.dvd_of_dvd_mul_left hdU
    have hdC : s₀ ∣ ∏ z ∈ R \ U, (z + 1) :=
      (show s₀ ∣ p₀ + 1 from ⟨32, by omega⟩).trans
        (Finset.dvd_prod_of_mem (fun z => z + 1) (mem_sdiff.mpr ⟨hp₀R, hp₀nU⟩))
    have hsqR : s₀ ^ 2 ∣ ∏ z ∈ R, (z + 1) := by
      rw [sq, ← Finset.prod_sdiff hUR (f := fun z => z + 1)]
      exact mul_dvd_mul hdC hdU'
    have hsqGlob : s₀ ^ 2 ∣ 2 ^ (a + 1) * 257 ^ e * 131347 * (∏ z ∈ R, z) := by
      rw [← hglob]
      exact hsqR.mul_left _
    have hcoA : Nat.Coprime (s₀ ^ 2) (2 ^ (a + 1) * 257 ^ e) :=
      ((hco2.pow_right (a + 1)).mul_right (hco257.pow_right e)).pow_left 2
    have hsq1 : s₀ ^ 2 ∣ 131347 * (∏ z ∈ R, z) := by
      rw [mul_assoc] at hsqGlob
      exact hcoA.dvd_of_dvd_mul_left hsqGlob
    exact hs₀nsq (((hcoR R Subset.rfl).pow_left 2).dvd_of_dvd_mul_right hsq1)

private theorem strip_global {a e p₀ s₀ D : ℕ} {R : Finset ℕ}
    (hp₀R : p₀ ∈ R) (hp₀1 : p₀ + 1 = 32 * s₀) (hD : 131347 * p₀ = D * s₀) (hs₀ : 0 < s₀)
    (hglob : (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 18 * (∏ z ∈ R, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * 131347 * (∏ z ∈ R, z)) :
    (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ R.erase p₀, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * D * (∏ z ∈ R.erase p₀, z) := by
  have h1 : ∏ z ∈ R, (z + 1) = (p₀ + 1) * ∏ z ∈ R.erase p₀, (z + 1) :=
    (Finset.mul_prod_erase R (fun z => z + 1) hp₀R).symm
  have h2 : ∏ z ∈ R, z = p₀ * ∏ z ∈ R.erase p₀, z :=
    (Finset.mul_prod_erase R (fun z => z) hp₀R).symm
  rw [h1, h2, hp₀1] at hglob
  apply Nat.eq_of_mul_eq_mul_left hs₀
  calc s₀ * ((2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * ∏ z ∈ R.erase p₀, (z + 1))
      = (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 18 * (32 * s₀ * ∏ z ∈ R.erase p₀, (z + 1)) := by ring
    _ = 2 ^ (a + 1) * 257 ^ e * 131347 * (p₀ * ∏ z ∈ R.erase p₀, z) := hglob
    _ = 2 ^ (a + 1) * 257 ^ e * (131347 * p₀) * ∏ z ∈ R.erase p₀, z := by ring
    _ = s₀ * (2 ^ (a + 1) * 257 ^ e * D * ∏ z ∈ R.erase p₀, z) := by rw [hD]; ring

private theorem strip_dyadic_mem {a i j u v p₀ s₀ : ℕ} {U : Finset ℕ}
    (hp₀U : p₀ ∈ U) (hp₀1 : p₀ + 1 = 32 * s₀) (hdv : s₀ ∣ v) (hs₀ : 0 < s₀)
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ U, (z + 1)) =
      2 ^ i * 257 ^ j * v * (∏ z ∈ U, z)) :
    (2 ^ a + 1) * 2 ^ (u + 5) * (∏ z ∈ U.erase p₀, (z + 1)) =
      2 ^ i * 257 ^ j * (v / s₀ * p₀) * (∏ z ∈ U.erase p₀, z) := by
  have h1 : ∏ z ∈ U, (z + 1) = (p₀ + 1) * ∏ z ∈ U.erase p₀, (z + 1) :=
    (Finset.mul_prod_erase U (fun z => z + 1) hp₀U).symm
  have h2 : ∏ z ∈ U, z = p₀ * ∏ z ∈ U.erase p₀, z :=
    (Finset.mul_prod_erase U (fun z => z) hp₀U).symm
  rw [h1, h2, hp₀1] at hdyad
  apply Nat.eq_of_mul_eq_mul_left hs₀
  calc s₀ * ((2 ^ a + 1) * 2 ^ (u + 5) * ∏ z ∈ U.erase p₀, (z + 1))
      = (2 ^ a + 1) * 2 ^ u * (32 * s₀ * ∏ z ∈ U.erase p₀, (z + 1)) := by rw [pow_add]; ring
    _ = 2 ^ i * 257 ^ j * v * (p₀ * ∏ z ∈ U.erase p₀, z) := hdyad
    _ = 2 ^ i * 257 ^ j * (s₀ * (v / s₀)) * (p₀ * ∏ z ∈ U.erase p₀, z) := by
          rw [Nat.mul_div_cancel' hdv]
    _ = s₀ * (2 ^ i * 257 ^ j * (v / s₀ * p₀) * ∏ z ∈ U.erase p₀, z) := by ring

private theorem val2_257_pow_add_one {e : ℕ} (_he : 1024 ∣ e) :
    (257 ^ e + 1).factorization 2 = 1 := by
  have hmod : (257 ^ e + 1) % 4 = 2 := by
    have h1 : 257 % 4 = 1 := by decide
    have h2 : 257 ^ e % 4 = 1 := by
      rw [Nat.pow_mod, h1, one_pow]
      rfl
    omega
  have hd2 : 2 ∣ 257 ^ e + 1 := by omega
  have hnd4 : ¬ 2 ^ 2 ∣ 257 ^ e + 1 := by omega
  have hge : 1 ≤ (257 ^ e + 1).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp (by simpa using hd2)
  have hlt : (257 ^ e + 1).factorization 2 < 2 := by
    by_contra h
    exact hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
  omega

private theorem val2_odd_zero {n : ℕ} (h : n % 2 = 1) : n.factorization 2 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (by omega)

private theorem budgets_and_companion {a e i j u v D : ℕ} {T W : Finset ℕ}
    (ha : 1 ≤ a) (he : 1024 ∣ e) (hWT : W ⊆ T)
    (hu23 : u ≤ 23) (hvD : v ∣ D) (hDodd : D % 2 = 1) (hDpos : 0 < D) (hD2 : D < 8388608)
    (heT : e = 1 + ∑ z ∈ T, (z + 1).factorization 257)
    (hjW : j = 1 + ∑ z ∈ W, (z + 1).factorization 257)
    (hTgood : ∀ z ∈ T, 3 ≤ z ∧ z.Prime)
    (hglob : (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * D * (∏ z ∈ T, z))
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) =
      2 ^ i * 257 ^ j * v * (∏ z ∈ W, z)) :
    let Vc := T \ W
    j ≤ e ∧ u ≤ i ∧ i ≤ a ∧
    e - j = ∑ z ∈ Vc, (z + 1).factorization 257 ∧
    i = u + ∑ z ∈ W, (z + 1).factorization 2 ∧
    a - i = (23 - u) + ∑ z ∈ Vc, (z + 1).factorization 2 ∧
    (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * (∏ z ∈ Vc, z) ∧
    a - i + u = Nat.log 2 (257 ^ j * v) ∧
    4194304 * (257 ^ j * v) < D * 2 ^ (a - i + u) := by
  set Vc := T \ W
  have hTpos : ∀ z ∈ T, 0 < z := fun z hz => (hTgood z hz).2.pos
  have hTne : ∀ z ∈ T, z ≠ 0 := fun z hz => (hTpos z hz).ne'
  have hWpos : ∀ z ∈ W, 0 < z := fun z hz => hTpos z (hWT hz)
  have hVpos : ∀ z ∈ Vc, 0 < z := fun z hz => hTpos z (mem_sdiff.mp hz).1
  have hTodd : ∀ S : Finset ℕ, S ⊆ T → (∏ z ∈ S, z).factorization 2 = 0 := by
    intro S hST
    rw [Nat.factorization_prod_apply (fun z hz => hTne z (hST hz))]
    refine Finset.sum_eq_zero fun z hz => ?_
    have hzP := (hTgood z (hST hz)).2
    have hz3 := (hTgood z (hST hz)).1
    exact Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hzP).mp hd
      omega
  have h2a_odd : (2 ^ a + 1).factorization 2 = 0 := by
    apply val2_odd_zero
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have h257_odd : (257 ^ e).factorization 2 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    simp [val2_odd_zero (n := 257) (by decide)]
  have h257j_odd : (257 ^ j).factorization 2 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    simp [val2_odd_zero (n := 257) (by decide)]
  have hvpos : 0 < v := Nat.pos_of_dvd_of_pos hvD hDpos
  have hvodd : v.factorization 2 = 0 := by
    apply val2_odd_zero
    have : ¬ 2 ∣ v := fun h2v => by
      have := dvd_trans h2v hvD
      omega
    omega
  have hDodd_f : D.factorization 2 = 0 := val2_odd_zero hDodd
  have hprodW_pos : 0 < ∏ z ∈ W, z := Finset.prod_pos hWpos
  have hprodW1_pos : 0 < ∏ z ∈ W, (z + 1) := Finset.prod_pos fun z _ => Nat.succ_pos z
  have hprodT_pos : 0 < ∏ z ∈ T, z := Finset.prod_pos hTpos
  have hprodT1_pos : 0 < ∏ z ∈ T, (z + 1) := Finset.prod_pos fun z _ => Nat.succ_pos z
  have hprodV_pos : 0 < ∏ z ∈ Vc, z := Finset.prod_pos hVpos
  have hprodV1_pos : 0 < ∏ z ∈ Vc, (z + 1) := Finset.prod_pos fun z _ => Nat.succ_pos z
  have h2_T : a = 23 + ∑ z ∈ T, (z + 1).factorization 2 := by
    have hf := congrArg (fun n : ℕ => n.factorization 2) hglob
    rw [factorization_mul4 (by positivity) (by positivity) (by positivity) hprodT1_pos.ne',
      factorization_mul4 (by positivity) (by positivity) hDpos.ne' hprodT_pos.ne',
      h2a_odd, val2_257_pow_add_one he, h257_odd, hDodd_f, hTodd T Subset.rfl,
      Nat.prime_two.factorization_pow, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Nat.factorization_prod_apply (fun z _ => (by omega : z + 1 ≠ 0))] at hf
    omega
  have h2_W : i = u + ∑ z ∈ W, (z + 1).factorization 2 := by
    have hf := congrArg (fun n : ℕ => n.factorization 2) hdyad
    rw [factorization_mul3 (by positivity) (by positivity) hprodW1_pos.ne',
      factorization_mul4 (by positivity) (by positivity) hvpos.ne' hprodW_pos.ne',
      h2a_odd, h257j_odd, hvodd, hTodd W hWT,
      Nat.prime_two.factorization_pow, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Finsupp.single_eq_same,
      Nat.factorization_prod_apply (fun z _ => (by omega : z + 1 ≠ 0))] at hf
    omega
  have hsum2_split : (∑ z ∈ W, (z + 1).factorization 2) +
      (∑ z ∈ Vc, (z + 1).factorization 2) = ∑ z ∈ T, (z + 1).factorization 2 := by
    rw [add_comm]
    exact Finset.sum_sdiff hWT
  have hsum257_split : (∑ z ∈ W, (z + 1).factorization 257) +
      (∑ z ∈ Vc, (z + 1).factorization 257) = ∑ z ∈ T, (z + 1).factorization 257 := by
    rw [add_comm]
    exact Finset.sum_sdiff hWT
  have hje : j ≤ e := by omega
  have hej : e - j = ∑ z ∈ Vc, (z + 1).factorization 257 := by omega
  have hui : u ≤ i := by omega
  have hia : i ≤ a := by omega
  have hai : a - i = (23 - u) + ∑ z ∈ Vc, (z + 1).factorization 2 := by omega
  have hcomp : (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * (∏ z ∈ Vc, z) := by
    have hKpos : 0 < (2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, (z + 1) := by positivity
    apply Nat.eq_of_mul_eq_mul_left hKpos
    have hprod1 : (∏ z ∈ W, (z + 1)) * (∏ z ∈ Vc, (z + 1)) = ∏ z ∈ T, (z + 1) := by
      rw [mul_comm]
      exact Finset.prod_sdiff hWT
    have hprod0 : (∏ z ∈ W, z) * (∏ z ∈ Vc, z) = ∏ z ∈ T, z := by
      rw [mul_comm]
      exact Finset.prod_sdiff hWT
    have hu_add : u + (23 - u) = 23 := by omega
    have hi_add : i + (a + 1 - i) = a + 1 := by omega
    have hj_add : j + (e - j) = e := by omega
    have hv_mul : v * (D / v) = D := Nat.mul_div_cancel' hvD
    calc ((2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, (z + 1)) *
          ((257 ^ e + 1) * 2 ^ (23 - u) * ∏ z ∈ Vc, (z + 1))
        = (2 ^ a + 1) * (257 ^ e + 1) * (2 ^ u * 2 ^ (23 - u)) *
          ((∏ z ∈ W, (z + 1)) * ∏ z ∈ Vc, (z + 1)) := by ring
      _ = (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * ∏ z ∈ T, (z + 1) := by
          rw [← pow_add, hu_add, hprod1]
      _ = 2 ^ (a + 1) * 257 ^ e * D * ∏ z ∈ T, z := hglob
      _ = (2 ^ i * 2 ^ (a + 1 - i)) * (257 ^ j * 257 ^ (e - j)) * (v * (D / v)) *
          ((∏ z ∈ W, z) * ∏ z ∈ Vc, z) := by
          rw [← pow_add, hi_add, ← pow_add, hj_add, hv_mul, hprod0]
      _ = (2 ^ i * 257 ^ j * v * ∏ z ∈ W, z) *
          (2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * ∏ z ∈ Vc, z) := by ring
      _ = ((2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, (z + 1)) *
          (2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * ∏ z ∈ Vc, z) := by rw [← hdyad]
  have hlog_lo : 2 ^ (a - i + u) < 257 ^ j * v := by
    have hle : ∏ z ∈ W, z ≤ ∏ z ∈ W, (z + 1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
    have hmul : 2 ^ i * 2 ^ (a - i + u) * ∏ z ∈ W, z < 2 ^ i * (257 ^ j * v) * ∏ z ∈ W, z := by
      have hpow : 2 ^ i * 2 ^ (a - i + u) = 2 ^ a * 2 ^ u := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      rw [hpow]
      calc 2 ^ a * 2 ^ u * ∏ z ∈ W, z
          < (2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, z := by gcongr; exact Nat.lt_succ_self _
        _ ≤ (2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, (z + 1) := by gcongr
        _ = 2 ^ i * (257 ^ j * v) * ∏ z ∈ W, z := by linear_combination hdyad
    have hK : 0 < 2 ^ i * ∏ z ∈ W, z := by positivity
    have hmul' : (2 ^ i * ∏ z ∈ W, z) * 2 ^ (a - i + u) <
        (2 ^ i * ∏ z ∈ W, z) * (257 ^ j * v) := by linear_combination hmul
    exact Nat.lt_of_mul_lt_mul_left hmul'
  have hgap : 4194304 * (257 ^ j * v) < D * 2 ^ (a - i + u) := by
    have hle : ∏ z ∈ Vc, z ≤ ∏ z ∈ Vc, (z + 1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
    have h1 : 257 ^ e * 2 ^ (23 - u) * ∏ z ∈ Vc, z <
        2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * ∏ z ∈ Vc, z := by
      calc 257 ^ e * 2 ^ (23 - u) * ∏ z ∈ Vc, z
          < (257 ^ e + 1) * 2 ^ (23 - u) * ∏ z ∈ Vc, z := by gcongr; exact Nat.lt_succ_self _
        _ ≤ (257 ^ e + 1) * 2 ^ (23 - u) * ∏ z ∈ Vc, (z + 1) := by gcongr
        _ = 2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * ∏ z ∈ Vc, z := hcomp
    have h2 : 257 ^ e * 2 ^ (23 - u) < 2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) :=
      Nat.lt_of_mul_lt_mul_right h1
    have h3 : (257 ^ (e - j) * 2) * (4194304 * (257 ^ j * v)) <
        (257 ^ (e - j) * 2) * (D * 2 ^ (a - i + u)) := by
      have hpow257 : 257 ^ (e - j) * 257 ^ j = 257 ^ e := by rw [← pow_add, Nat.sub_add_cancel hje]
      have hpow2a : 2 ^ (23 - u) * 2 ^ u = 2 * 4194304 := by
        rw [← pow_add, show 23 - u + u = 23 by omega]; decide
      have hpow2b : 2 ^ (a + 1 - i) * 2 ^ u = 2 * 2 ^ (a - i + u) := by
        rw [← pow_add, show a + 1 - i + u = (a - i + u) + 1 by omega, pow_succ']
      have hv_mul : v * (D / v) = D := Nat.mul_div_cancel' hvD
      have hmulv := Nat.mul_lt_mul_of_pos_right h2 (by positivity : 0 < 2 ^ u * v)
      have hL : (257 ^ e * 2 ^ (23 - u)) * (2 ^ u * v) =
          (257 ^ (e - j) * 2) * (4194304 * (257 ^ j * v)) := by
        calc (257 ^ e * 2 ^ (23 - u)) * (2 ^ u * v)
            = 257 ^ e * (2 ^ (23 - u) * 2 ^ u) * v := by ring
          _ = (257 ^ (e - j) * 257 ^ j) * (2 * 4194304) * v := by rw [hpow257, hpow2a]
          _ = (257 ^ (e - j) * 2) * (4194304 * (257 ^ j * v)) := by ring
      have hR : (2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v)) * (2 ^ u * v) =
          (257 ^ (e - j) * 2) * (D * 2 ^ (a - i + u)) := by
        calc (2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v)) * (2 ^ u * v)
            = 257 ^ (e - j) * (2 ^ (a + 1 - i) * 2 ^ u) * (v * (D / v)) := by ring
          _ = 257 ^ (e - j) * (2 * 2 ^ (a - i + u)) * D := by rw [hpow2b, hv_mul]
          _ = (257 ^ (e - j) * 2) * (D * 2 ^ (a - i + u)) := by ring
      rw [← hL, ← hR]
      exact hmulv
    exact Nat.lt_of_mul_lt_mul_left h3
  have hlog_hi : 257 ^ j * v < 2 ^ (a - i + u + 1) := by
    have h1 : 4194304 * (257 ^ j * v) < 4194304 * 2 ^ (a - i + u + 1) := by
      calc 4194304 * (257 ^ j * v) < D * 2 ^ (a - i + u) := hgap
        _ < 8388608 * 2 ^ (a - i + u) := Nat.mul_lt_mul_of_pos_right hD2 (by positivity)
        _ = 4194304 * 2 ^ (a - i + u + 1) := by rw [pow_succ']; ring
    exact Nat.lt_of_mul_lt_mul_left h1
  have hlog : a - i + u = Nat.log 2 (257 ^ j * v) := by
    have hge : a - i + u ≤ Nat.log 2 (257 ^ j * v) :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) hlog_lo.le
    have hlt : Nat.log 2 (257 ^ j * v) < a - i + u + 1 :=
      Nat.log_lt_of_lt_pow (by positivity) hlog_hi
    omega
  exact ⟨hje, hui, hia, hej, h2_W, hai, hcomp, hlog, hgap⟩

/- ### Part 3: Extended least-prime sieve up to 16384 -/

private theorem gap_prime {a e D : ℕ} {T : Finset ℕ} (hpos : ∀ z ∈ T, 0 < z)
    (hglob : (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * D * (∏ z ∈ T, z)) :
    ∀ r ∈ T, 4194304 * (r + 1) < D * r := by
  intro r hr
  have h1 : ∏ z ∈ T, (z + 1) = (r + 1) * ∏ z ∈ T.erase r, (z + 1) :=
    (Finset.mul_prod_erase T (fun z => z + 1) hr).symm
  have h2 : ∏ z ∈ T, z = r * ∏ z ∈ T.erase r, z :=
    (Finset.mul_prod_erase T (fun z => z) hr).symm
  have hle : ∏ z ∈ T.erase r, z ≤ ∏ z ∈ T.erase r, (z + 1) :=
    Finset.prod_le_prod' fun _ _ => Nat.le_succ _
  have hpe : 0 < ∏ z ∈ T.erase r, z := Finset.prod_pos fun x hx => hpos x (mem_of_mem_erase hx)
  have hab : 2 ^ a * 257 ^ e < (2 ^ a + 1) * (257 ^ e + 1) := by
    calc 2 ^ a * 257 ^ e ≤ (2 ^ a + 1) * 257 ^ e := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ < (2 ^ a + 1) * (257 ^ e + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.succ_pos _)
  have hlt : 2 ^ a * 257 ^ e * 2 ^ 23 * (r + 1) * ∏ z ∈ T.erase r, z <
      2 ^ (a + 1) * 257 ^ e * D * r * ∏ z ∈ T.erase r, z := by
    calc 2 ^ a * 257 ^ e * 2 ^ 23 * (r + 1) * ∏ z ∈ T.erase r, z
        < (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (r + 1) * ∏ z ∈ T.erase r, z := by gcongr
      _ ≤ (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (r + 1) * ∏ z ∈ T.erase r, (z + 1) := by gcongr
      _ = 2 ^ (a + 1) * 257 ^ e * D * r * ∏ z ∈ T.erase r, z := by
          rw [h1, h2] at hglob; linear_combination hglob
  set K := 2 * (2 ^ a * 257 ^ e) * ∏ z ∈ T.erase r, z
  have hK : K * (4194304 * (r + 1)) < K * (D * r) := by
    have hL : K * (4194304 * (r + 1)) = 2 ^ a * 257 ^ e * 2 ^ 23 * (r + 1) * ∏ z ∈ T.erase r, z := by
      dsimp only [K]; ring
    have hR : K * (D * r) = 2 ^ (a + 1) * 257 ^ e * D * r * ∏ z ∈ T.erase r, z := by
      dsimp only [K]; rw [pow_succ]; ring
    rw [hL, hR]; exact hlt
  exact Nat.lt_of_mul_lt_mul_left hK

private theorem dvd_prod_three_primes {d p₁ p₂ p₃ : ℕ}
    (h1 : p₁.Prime) (h2 : p₂.Prime) (h3 : p₃.Prime) (hd : d ∣ p₁ * p₂ * p₃) :
    d ∈ ([1, p₁, p₂, p₃, p₁ * p₂, p₁ * p₃, p₂ * p₃, p₁ * p₂ * p₃] : List ℕ) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨c, e, hc, he, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul ha
  rcases (Nat.dvd_prime h1).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime h2).mp he with rfl | rfl <;>
    rcases (Nat.dvd_prime h3).mp hb with rfl | rfl <;>
    simp

private theorem min_prime_factor_split {a e D r : ℕ} {T : Finset ℕ}
    (hP : ∀ z ∈ T, 3 < z ∧ z.Prime)
    (hglob : (2 ^ a + 1) * (257 ^ e + 1) * 2 ^ 23 * (∏ z ∈ T, (z + 1)) =
      2 ^ (a + 1) * 257 ^ e * D * (∏ z ∈ T, z))
    (hr : r ∈ T) (hmin : ∀ z ∈ T, r ≤ z) (hlt : r < 16384) :
    ∃ s k d : ℕ, s < 15 ∧ k < 2 ∧ d ∣ D ∧ d ≤ 16384 ∧ r + 1 = 2 ^ s * 257 ^ k * d := by
  have hcoT : Nat.Coprime (r + 1) (∏ z ∈ T, z) := by
    refine Nat.coprime_prod_right_iff.mpr fun z hz => ?_
    refine ((hP z hz).2.coprime_iff_not_dvd.mpr fun hd => ?_).symm
    have hrz := hmin z hz
    have hzr1 := Nat.le_of_dvd (Nat.succ_pos r) hd
    have hcases : z = r ∨ z = r + 1 := by omega
    rcases hcases with rfl | rfl
    · have : z ∣ 1 := (Nat.dvd_add_right (dvd_refl z)).mp hd
      have := Nat.le_of_dvd (by decide : 0 < 1) this
      have := (hP z hz).1
      omega
    · have ho1 := Nat.odd_iff.mp ((hP r hr).2.odd_of_ne_two (by have := (hP r hr).1; omega))
      have ho2 := Nat.odd_iff.mp ((hP (r + 1) hz).2.odd_of_ne_two (by have := (hP (r + 1) hz).1; omega))
      omega
  have hd_prod : r + 1 ∣ 2 ^ (a + 1) * 257 ^ e * D * ∏ z ∈ T, z := by
    rw [← hglob]
    exact (Finset.dvd_prod_of_mem (fun z => z + 1) hr).mul_left _
  have hd_rhs : r + 1 ∣ 2 ^ (a + 1) * 257 ^ e * D := hcoT.dvd_of_dvd_mul_right hd_prod
  have hp257 : Nat.Prime 257 := by norm_num
  set s := (r + 1).factorization 2
  set k := (r + 1).factorization 257
  set d := (r + 1) / (2 ^ s * 257 ^ k)
  have hd2s : 2 ^ s ∣ r + 1 := Nat.ordProj_dvd (r + 1) 2
  have hd257k : 257 ^ k ∣ r + 1 := Nat.ordProj_dvd (r + 1) 257
  have hco2_257 : Nat.Coprime (2 ^ s) (257 ^ k) :=
    ((by decide : Nat.Coprime 2 257).pow_left s).pow_right k
  have hd_pow : 2 ^ s * 257 ^ k ∣ r + 1 := hco2_257.mul_dvd_of_dvd_of_dvd hd2s hd257k
  have heq : r + 1 = 2 ^ s * 257 ^ k * d := (Nat.mul_div_cancel' hd_pow).symm
  have hdne : d ≠ 0 := fun h0 => by rw [h0, mul_zero] at heq; omega
  have hs_lt : s < 15 := by
    by_contra h
    have h15 : 2 ^ 15 ∣ r + 1 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mpr (by omega)
    have h32768 : 32768 ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) (by simpa using h15)
    omega
  have hk_lt : k < 2 := by
    by_contra h
    have h2 : 257 ^ 2 ∣ r + 1 :=
      (hp257.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mpr (by omega)
    have h66049 : 66049 ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) (by simpa using h2)
    omega
  have hdn2 : ¬ 2 ∣ d := by
    intro h2d
    have hf := congrArg (fun n : ℕ => n.factorization 2) heq
    rw [Nat.factorization_mul (by positivity) hdne, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, Finsupp.smul_apply, val2_odd_zero (n := 257) (by decide),
      smul_zero, add_zero] at hf
    have h1 : 1 ≤ d.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hdne).mp (by rw [pow_one]; exact h2d)
    omega
  have hdn257 : ¬ 257 ∣ d := by
    intro h257d
    have hf := congrArg (fun n : ℕ => n.factorization 257) heq
    rw [Nat.factorization_mul (by positivity) hdne, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply, hp257.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 257 ∣ 2), smul_zero, zero_add] at hf
    have h1 : 1 ≤ d.factorization 257 :=
      (hp257.pow_dvd_iff_le_factorization hdne).mp (by rw [pow_one]; exact h257d)
    omega
  have hd_dvd_r1 : d ∣ r + 1 := ⟨2 ^ s * 257 ^ k, by rw [mul_comm]; exact heq⟩
  have hco2 : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hdn2).symm
  have hco257 : Nat.Coprime d 257 := (hp257.coprime_iff_not_dvd.mpr hdn257).symm
  have hdD : d ∣ D :=
    ((hco2.pow_right (a + 1)).mul_right (hco257.pow_right e)).dvd_of_dvd_mul_left (hd_dvd_r1.trans hd_rhs)
  have hd_le : d ≤ 16384 := (Nat.le_of_dvd (Nat.succ_pos r) hd_dvd_r1).trans (by omega)
  exact ⟨s, k, d, hs_lt, hk_lt, hdD, hd_le, heq⟩

set_option maxRecDepth 8000 in
private theorem sieve607_table :
    ∀ s : Fin 15, ∀ k : Fin 2, ∀ d ∈ ([1, 31, 223, 607, 6913] : List ℕ),
      let n := 2 ^ s.val * 257 ^ k.val * d
      n ≤ 16384 → 4194304 * n < 4196191 * (n - 1) →
        n - 1 ∈ ([3967, 4111, 8191] : List ℕ) ∨ ¬ Nat.Prime (n - 1) := by decide +kernel

set_option maxRecDepth 8000 in
private theorem sieve991_table :
    ∀ s : Fin 15, ∀ k : Fin 2, ∀ d ∈ ([1, 19, 223, 991, 4237] : List ℕ),
      let n := 2 ^ s.val * 257 ^ k.val * d
      n ≤ 16384 → 4194304 * n < 4198867 * (n - 1) →
        n - 1 ∈ ([1783, 4111, 7927, 8191] : List ℕ) ∨ ¬ Nat.Prime (n - 1) := by decide +kernel

private theorem prime_mod_six_eq_one {p : ℕ} (h607 : 607 ≤ p) (hp : p.Prime) (hn3 : ¬ 3 ∣ p + 1) :
    p % 6 = 1 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hnd3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp h
    omega
  have hmod3 : p % 3 = 1 := by
    have hcases : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hcases with h | h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnd3
    · exact h
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hn3
  omega

/- ### Part 4: Exact seed factorizations, cofactor laws, root law, and ancestor chains -/

private theorem seed_val_257 {a : ℕ} (ha : a % 16 = 8) (hn257 : ¬ 257 ∣ a) :
    (2 ^ a + 1).factorization 257 = 1 := by
  have hp257 : Nat.Prime 257 := by norm_num
  let : Fact (Nat.Prime 257) := ⟨hp257⟩
  have hodd : Odd (a / 8) := by rw [Nat.odd_iff]; omega
  have hdecomp : a = 8 * (a / 8) := by omega
  have hpow : 2 ^ a = 256 ^ (a / 8) := by
    calc 2 ^ a = 2 ^ (8 * (a / 8)) := congrArg (fun t : ℕ => 2 ^ t) hdecomp
      _ = 256 ^ (a / 8) := by rw [pow_mul]; rfl
  have hlte := padicValNat.pow_add_pow (p := 257) (x := 256) (y := 1)
    (by decide) (by decide) (by decide) hodd
  have hzero : padicValNat 257 (a / 8) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    exact hn257 (hd.trans ⟨8, by omega⟩)
  rw [Nat.factorization_def _ hp257, hpow]
  simpa only [one_pow, hzero, add_zero, show padicValNat 257 (256 + 1) = 1 by decide +kernel] using hlte

private theorem dyadic_seed_factorization {a i j u v D : ℕ} {W : Finset ℕ}
    (ha : a % 16 = 8) (hn257 : ¬ 257 ∣ a) (hvD : v ∣ D) (hDpos : 0 < D)
    (hD_not_dvd : ∀ q : ℕ, q.Prime → q ∣ D → ¬ q ∣ 2 ^ a + 1)
    (hWgood : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime)
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z)) :
    2 ^ a + 1 = 257 * ∏ z ∈ W.filter (· ∣ 2 ^ a + 1), z := by
  set S := W.filter (· ∣ 2 ^ a + 1)
  have hposL : 2 ^ a + 1 ≠ 0 := by positivity
  have hSpos : 0 < ∏ z ∈ S, z := Finset.prod_pos fun z hz => (hWgood z (mem_filter.mp hz).1).2.pos
  have hposR : 257 * ∏ z ∈ S, z ≠ 0 := mul_ne_zero (by decide) hSpos.ne'
  have hvpos : 0 < v := Nat.pos_of_dvd_of_pos hvD hDpos
  have hprodW_pos : 0 < ∏ z ∈ W, z := Finset.prod_pos fun z hz => (hWgood z hz).2.pos
  have hprodW1_pos : 0 < ∏ z ∈ W, (z + 1) := Finset.prod_pos fun z _ => Nat.succ_pos z
  apply Nat.eq_of_factorization_eq hposL hposR
  intro q
  by_cases hq : q.Prime
  · by_cases hq2 : q = 2
    · subst hq2
      have h2a : (2 ^ a + 1).factorization 2 = 0 := by
        apply val2_odd_zero
        have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
        omega
      have hS2 : (∏ z ∈ S, z).factorization 2 = 0 := by
        rw [Nat.factorization_prod_apply (fun z hz => (hWgood z (mem_filter.mp hz).1).2.ne_zero)]
        refine Finset.sum_eq_zero fun z hz => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hWgood z (mem_filter.mp hz).1).2).mp hd
        have := (hWgood z (mem_filter.mp hz).1).1
        omega
      rw [h2a, Nat.factorization_mul (by decide) hSpos.ne', Finsupp.add_apply,
        val2_odd_zero (n := 257) (by decide), hS2]
    · by_cases hq257 : q = 257
      · subst hq257
        have hp257 : Nat.Prime 257 := by norm_num
        have hS257 : (∏ z ∈ S, z).factorization 257 = 0 := by
          rw [Nat.factorization_prod_apply (fun z hz => (hWgood z (mem_filter.mp hz).1).2.ne_zero)]
          refine Finset.sum_eq_zero fun z hz => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
          have := (Nat.prime_dvd_prime_iff_eq hp257 (hWgood z (mem_filter.mp hz).1).2).mp hd
          have := (hWgood z (mem_filter.mp hz).1).1
          omega
        rw [seed_val_257 ha hn257, Nat.factorization_mul (by decide) hSpos.ne',
          Finsupp.add_apply, hp257.factorization_self, hS257, add_zero]
      · have hSval : (257 * ∏ z ∈ S, z).factorization q = if q ∈ S then 1 else 0 := by
          have hp257 : Nat.Prime 257 := by norm_num
          rw [Nat.factorization_mul (by decide) hSpos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hq257 ((Nat.prime_dvd_prime_iff_eq hq hp257).mp hd)),
            zero_add, Nat.factorization_prod_apply (fun z hz => (hWgood z (mem_filter.mp hz).1).2.ne_zero)]
          calc ∑ z ∈ S, z.factorization q
              = ∑ z ∈ S, (if z = q then 1 else 0) := by
                refine Finset.sum_congr rfl fun z hz => ?_
                rw [(hWgood z (mem_filter.mp hz).1).2.factorization, Finsupp.single_apply]
            _ = if q ∈ S then 1 else 0 := by simp
        rw [hSval]
        by_cases hqdvd : q ∣ 2 ^ a + 1
        · have hqnv : ¬ q ∣ v := fun hqv => hD_not_dvd q hq (hqv.trans hvD) hqdvd
          have hqW : q ∈ W := by
            have hdR : q ∣ 2 ^ i * 257 ^ j * v * ∏ z ∈ W, z := by
              rw [← hdyad]
              exact (hqdvd.mul_right _).mul_right _
            have hco2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
            have hco257 : Nat.Coprime q 257 :=
              (Nat.coprime_primes hq (by norm_num : Nat.Prime 257)).mpr hq257
            have hcov : Nat.Coprime q v := hq.coprime_iff_not_dvd.mpr hqnv
            have hqprod : q ∣ ∏ z ∈ W, z :=
              (((hco2.pow_right i).mul_right (hco257.pow_right j)).mul_right hcov).dvd_of_dvd_mul_left hdR
            obtain ⟨z, hzW, hqz⟩ := hq.prime.exists_mem_finset_dvd hqprod
            have heq := (Nat.prime_dvd_prime_iff_eq hq (hWgood z hzW).2).mp hqz
            rwa [heq]
          have hqS : q ∈ S := mem_filter.mpr ⟨hqW, hqdvd⟩
          rw [if_pos hqS]
          have hge1 : 1 ≤ (2 ^ a + 1).factorization q :=
            (hq.pow_dvd_iff_le_factorization hposL).mp (by rw [pow_one]; exact hqdvd)
          have hle1 : (2 ^ a + 1).factorization q ≤ 1 := by
            have hf := congrArg (fun n : ℕ => n.factorization q) hdyad
            have hp257 : Nat.Prime 257 := by norm_num
            have hvq : v.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqnv
            have h2q : (2 ^ i).factorization q = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply,
                Nat.factorization_eq_zero_of_not_dvd fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd),
                smul_zero]
            have h257q : (257 ^ j).factorization q = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply,
                Nat.factorization_eq_zero_of_not_dvd fun hd => hq257 ((Nat.prime_dvd_prime_iff_eq hq hp257).mp hd),
                smul_zero]
            have hWq : (∏ z ∈ W, z).factorization q = 1 := by
              rw [Nat.factorization_prod_apply (fun z hz => (hWgood z hz).2.ne_zero)]
              calc ∑ z ∈ W, z.factorization q
                  = ∑ z ∈ W, (if z = q then 1 else 0) :=
                    Finset.sum_congr rfl fun z hz => by
                      rw [(hWgood z hz).2.factorization, Finsupp.single_apply]
                _ = 1 := by simp [hqW]
            rw [factorization_mul3 hposL (by positivity) hprodW1_pos.ne',
              factorization_mul4 (by positivity) (by positivity) hvpos.ne' hprodW_pos.ne',
              h2q, h257q, hvq, hWq] at hf
            omega
          omega
        · have hqnS : q ∉ S := fun h => hqdvd (mem_filter.mp h).2
          rw [if_neg hqnS]
          exact Nat.factorization_eq_zero_of_not_dvd hqdvd
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private theorem companion_seed_factorization {a e i j u v D : ℕ} {Vc : Finset ℕ}
    (he : 1024 ∣ e) (hvD : v ∣ D) (hDpos : 0 < D)
    (hD_not_dvd : ∀ q : ℕ, q.Prime → q ∣ D → ¬ q ∣ 257 ^ e + 1)
    (hVgood : ∀ z ∈ Vc, 1783 ≤ z ∧ z.Prime)
    (hcomp : (257 ^ e + 1) * 2 ^ (23 - u) * (∏ z ∈ Vc, (z + 1)) =
      2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * (∏ z ∈ Vc, z)) :
    257 ^ e + 1 = 2 * ∏ z ∈ Vc.filter (· ∣ 257 ^ e + 1), z := by
  set S := Vc.filter (· ∣ 257 ^ e + 1)
  have hposL : 257 ^ e + 1 ≠ 0 := by positivity
  have hSpos : 0 < ∏ z ∈ S, z := Finset.prod_pos fun z hz => (hVgood z (mem_filter.mp hz).1).2.pos
  have hposR : 2 * ∏ z ∈ S, z ≠ 0 := mul_ne_zero (by decide) hSpos.ne'
  have hDv_dvd : D / v ∣ D := Nat.div_dvd_of_dvd hvD
  have hDv_pos : 0 < D / v := Nat.pos_of_dvd_of_pos hDv_dvd hDpos
  have hprodV_pos : 0 < ∏ z ∈ Vc, z := Finset.prod_pos fun z hz => (hVgood z hz).2.pos
  have hprodV1_pos : 0 < ∏ z ∈ Vc, (z + 1) := Finset.prod_pos fun z _ => Nat.succ_pos z
  apply Nat.eq_of_factorization_eq hposL hposR
  intro q
  by_cases hq : q.Prime
  · by_cases hq2 : q = 2
    · subst hq2
      have hS2 : (∏ z ∈ S, z).factorization 2 = 0 := by
        rw [Nat.factorization_prod_apply (fun z hz => (hVgood z (mem_filter.mp hz).1).2.ne_zero)]
        refine Finset.sum_eq_zero fun z hz => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hVgood z (mem_filter.mp hz).1).2).mp hd
        have := (hVgood z (mem_filter.mp hz).1).1
        omega
      rw [val2_257_pow_add_one he, Nat.factorization_mul (by decide) hSpos.ne',
        Finsupp.add_apply, Nat.prime_two.factorization_self, hS2, add_zero]
    · by_cases hq257 : q = 257
      · subst hq257
        have hp257 : Nat.Prime 257 := by norm_num
        have hnd : ¬ 257 ∣ 257 ^ e + 1 := fun hd => by
          have he1 : 1 ≤ e := by
            by_contra h0
            have he0 : e = 0 := by omega
            subst he0
            exact absurd hd (by decide)
          have h1 : 257 ∣ 1 := (Nat.dvd_add_right (dvd_pow_self 257 (by omega))).mp hd
          have := Nat.le_of_dvd (by decide : 0 < 1) h1
          omega
        have hS257 : (∏ z ∈ S, z).factorization 257 = 0 := by
          rw [Nat.factorization_prod_apply (fun z hz => (hVgood z (mem_filter.mp hz).1).2.ne_zero)]
          refine Finset.sum_eq_zero fun z hz => Nat.factorization_eq_zero_of_not_dvd fun hd => ?_
          have := (Nat.prime_dvd_prime_iff_eq hp257 (hVgood z (mem_filter.mp hz).1).2).mp hd
          have := (hVgood z (mem_filter.mp hz).1).1
          omega
        rw [Nat.factorization_eq_zero_of_not_dvd hnd,
          Nat.factorization_mul (by decide) hSpos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 257 ∣ 2), hS257]
      · have hSval : (2 * ∏ z ∈ S, z).factorization q = if q ∈ S then 1 else 0 := by
          rw [Nat.factorization_mul (by decide) hSpos.ne', Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)),
            zero_add, Nat.factorization_prod_apply (fun z hz => (hVgood z (mem_filter.mp hz).1).2.ne_zero)]
          calc ∑ z ∈ S, z.factorization q
              = ∑ z ∈ S, (if z = q then 1 else 0) :=
                Finset.sum_congr rfl fun z hz => by
                  rw [(hVgood z (mem_filter.mp hz).1).2.factorization, Finsupp.single_apply]
            _ = if q ∈ S then 1 else 0 := by simp
        rw [hSval]
        by_cases hqdvd : q ∣ 257 ^ e + 1
        · have hqnDv : ¬ q ∣ D / v := fun h => hD_not_dvd q hq (h.trans hDv_dvd) hqdvd
          have hqV : q ∈ Vc := by
            have hdR : q ∣ 2 ^ (a + 1 - i) * 257 ^ (e - j) * (D / v) * ∏ z ∈ Vc, z := by
              rw [← hcomp]
              exact (hqdvd.mul_right _).mul_right _
            have hco2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
            have hco257 : Nat.Coprime q 257 :=
              (Nat.coprime_primes hq (by norm_num : Nat.Prime 257)).mpr hq257
            have hcoDv : Nat.Coprime q (D / v) := hq.coprime_iff_not_dvd.mpr hqnDv
            have hqprod : q ∣ ∏ z ∈ Vc, z :=
              (((hco2.pow_right _).mul_right (hco257.pow_right _)).mul_right hcoDv).dvd_of_dvd_mul_left hdR
            obtain ⟨z, hzV, hqz⟩ := hq.prime.exists_mem_finset_dvd hqprod
            have heq := (Nat.prime_dvd_prime_iff_eq hq (hVgood z hzV).2).mp hqz
            rwa [heq]
          have hqS : q ∈ S := mem_filter.mpr ⟨hqV, hqdvd⟩
          rw [if_pos hqS]
          have hge1 : 1 ≤ (257 ^ e + 1).factorization q :=
            (hq.pow_dvd_iff_le_factorization hposL).mp (by rw [pow_one]; exact hqdvd)
          have hle1 : (257 ^ e + 1).factorization q ≤ 1 := by
            have hf := congrArg (fun n : ℕ => n.factorization q) hcomp
            have hp257 : Nat.Prime 257 := by norm_num
            have hDvq : (D / v).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqnDv
            have h2q : (2 ^ (a + 1 - i)).factorization q = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply,
                Nat.factorization_eq_zero_of_not_dvd fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd),
                smul_zero]
            have h257q : (257 ^ (e - j)).factorization q = 0 := by
              rw [Nat.factorization_pow, Finsupp.smul_apply,
                Nat.factorization_eq_zero_of_not_dvd fun hd => hq257 ((Nat.prime_dvd_prime_iff_eq hq hp257).mp hd),
                smul_zero]
            have hVq : (∏ z ∈ Vc, z).factorization q = 1 := by
              rw [Nat.factorization_prod_apply (fun z hz => (hVgood z hz).2.ne_zero)]
              calc ∑ z ∈ Vc, z.factorization q
                  = ∑ z ∈ Vc, (if z = q then 1 else 0) :=
                    Finset.sum_congr rfl fun z hz => by
                      rw [(hVgood z hz).2.factorization, Finsupp.single_apply]
                _ = 1 := by simp [hqV]
            rw [factorization_mul3 hposL (by positivity) hprodV1_pos.ne',
              factorization_mul4 (by positivity) (by positivity) hDv_pos.ne' hprodV_pos.ne',
              h2q, h257q, hDvq, hVq] at hf
            omega
          omega
        · have hqnS : q ∉ S := fun h => hqdvd (mem_filter.mp h).2
          rw [if_neg hqnS]
          exact Nat.factorization_eq_zero_of_not_dvd hqdvd
  · rw [Nat.factorization_eq_zero_of_not_prime _ hq, Nat.factorization_eq_zero_of_not_prime _ hq]

private theorem sq_257_lower_bound {r : ℕ} (hrp : r.Prime) (hr3 : ¬ 3 ∣ r + 1)
    (hr257 : 2 ≤ (r + 1).factorization 257) (hr607 : 607 ≤ r) :
    528391 ≤ r := by
  have hp257 : Nat.Prime 257 := by norm_num
  have hodd : r % 2 = 1 := Nat.odd_iff.mp (hrp.odd_of_ne_two (by omega))
  have hd2 : 2 ∣ r + 1 := by omega
  have hd257 : 257 ^ 2 ∣ r + 1 :=
    (hp257.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mpr hr257
  have hco : Nat.Coprime 2 (257 ^ 2) := (by decide : Nat.Coprime 2 257).pow_right 2
  have hd : 132098 ∣ r + 1 := by
    have hmul : 2 * 257 ^ 2 = 132098 := by norm_num
    rw [← hmul]
    exact hco.mul_dvd_of_dvd_of_dvd hd2 hd257
  obtain ⟨m, hm⟩ := hd
  clear hr257 hp257 hodd hd2 hd257 hco
  match m with
  | 0 => omega
  | 1 =>
      have h7 : 7 ∣ r := ⟨18871, by omega⟩
      rcases hrp.eq_one_or_self_of_dvd 7 h7 with h | h <;> omega
  | 2 =>
      have h5 : 5 ∣ r := ⟨52839, by omega⟩
      rcases hrp.eq_one_or_self_of_dvd 5 h5 with h | h <;> omega
  | 3 => exact absurd ⟨132098, by omega⟩ hr3
  | _ + 4 => omega

private theorem prod_primes_mod_three {S : Finset ℕ} (h : ∀ p ∈ S, p % 3 = 1) :
    (∏ p ∈ S, p) % 3 = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Nat.mul_mod, h a (mem_insert_self a s),
        ih (fun p hp => h p (mem_insert_of_mem hp))]

private theorem squarefree_eq_prod_primeFactors {q : ℕ} (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q = ∏ p ∈ q.primeFactors, p := by
  have hprod_ne : ∏ p ∈ q.primeFactors, p ≠ 0 :=
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos).ne'
  apply Nat.eq_of_factorization_eq hq0 hprod_ne
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_prod_apply (fun x hx => (Nat.prime_of_mem_primeFactors hx).ne_zero)]
    have hsum : ∑ x ∈ q.primeFactors, x.factorization p = if p ∈ q.primeFactors then 1 else 0 := by
      calc ∑ x ∈ q.primeFactors, x.factorization p
          = ∑ x ∈ q.primeFactors, (if x = p then 1 else 0) :=
            Finset.sum_congr rfl fun x hx => by
              rw [(Nat.prime_of_mem_primeFactors hx).factorization, Finsupp.single_apply]
        _ = if p ∈ q.primeFactors then 1 else 0 := by simp
    rw [hsum]
    by_cases hpd : p ∣ q
    · rw [if_pos (Nat.mem_primeFactors.mpr ⟨hp, hpd, hq0⟩)]
      have hge1 : 1 ≤ q.factorization p :=
        (hp.pow_dvd_iff_le_factorization hq0).mp (by rw [pow_one]; exact hpd)
      have hle1 : q.factorization p ≤ 1 := by
        by_contra h2
        have hsqd : p * p ∣ q := by
          simpa [sq] using (hp.pow_dvd_iff_le_factorization hq0).mpr (by omega : 2 ≤ q.factorization p)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hsqd))
      omega
    · rw [if_neg (fun hm => hpd (Nat.dvd_of_mem_primeFactors hm))]
      exact Nat.factorization_eq_zero_of_not_dvd hpd
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem cofactor_structure {a i j u v D r : ℕ} {W : Finset ℕ}
    (hvD : v ∣ D) (hDsq : Squarefree D) (hDmod3 : ∀ p : ℕ, p.Prime → p ∣ D → p % 3 = 1)
    (hDlt : ∀ p : ℕ, p.Prime → p ∣ D → p < 1783)
    (hWgood : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1)
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z))
    (hrW : r ∈ W) :
    let s := (r + 1).factorization 2
    let k := (r + 1).factorization 257
    let q := (r + 1) / (2 ^ s * 257 ^ k)
    1 ≤ s ∧ Odd (s + k) ∧ r + 1 = 2 ^ s * 257 ^ k * q ∧
      Squarefree q ∧ q % 3 = 1 ∧ q ∣ v * ∏ z ∈ W, z := by
  set s := (r + 1).factorization 2
  set k := (r + 1).factorization 257
  set q := (r + 1) / (2 ^ s * 257 ^ k)
  have hp257 : Nat.Prime 257 := by norm_num
  have hrp := (hWgood r hrW).2.1
  have hr1783 := (hWgood r hrW).1
  have hrn3 := (hWgood r hrW).2.2.1
  have hs1 : 1 ≤ s := by
    have hodd : r % 2 = 1 := Nat.odd_iff.mp (hrp.odd_of_ne_two (by omega))
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mp (by omega)
  have hd2s : 2 ^ s ∣ r + 1 := Nat.ordProj_dvd (r + 1) 2
  have hd257k : 257 ^ k ∣ r + 1 := Nat.ordProj_dvd (r + 1) 257
  have hco2_257 : Nat.Coprime (2 ^ s) (257 ^ k) :=
    ((by decide : Nat.Coprime 2 257).pow_left s).pow_right k
  have hd_prod : 2 ^ s * 257 ^ k ∣ r + 1 := hco2_257.mul_dvd_of_dvd_of_dvd hd2s hd257k
  have heq : r + 1 = 2 ^ s * 257 ^ k * q := (Nat.mul_div_cancel' hd_prod).symm
  have hqne : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at heq; omega
  have hqn2 : ¬ 2 ∣ q := by
    intro h2q
    have hf := congrArg (fun n : ℕ => n.factorization 2) heq
    rw [Nat.factorization_mul (by positivity) hqne, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, Finsupp.smul_apply, val2_odd_zero (n := 257) (by decide),
      smul_zero, add_zero] at hf
    have hq2 : 1 ≤ q.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hqne).mp (by simpa using h2q)
    omega
  have hqn257 : ¬ 257 ∣ q := by
    intro h257q
    have hf := congrArg (fun n : ℕ => n.factorization 257) heq
    rw [Nat.factorization_mul (by positivity) hqne, Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply, Finsupp.add_apply, hp257.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 257 ∣ 2), smul_zero, zero_add] at hf
    have hq257 : 1 ≤ q.factorization 257 := (hp257.pow_dvd_iff_le_factorization hqne).mp (by simpa using h257q)
    omega
  have hq_dvd_rhs : q ∣ 2 ^ i * 257 ^ j * (v * ∏ z ∈ W, z) := by
    have hqr1 : q ∣ r + 1 := ⟨2 ^ s * 257 ^ k, by rw [mul_comm]; exact heq⟩
    have h1 : q ∣ (2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, (z + 1) :=
      (hqr1.trans (Finset.dvd_prod_of_mem (fun z => z + 1) hrW)).mul_left _
    rw [hdyad, mul_assoc] at h1
    exact h1
  have hq_dvd_vW : q ∣ v * ∏ z ∈ W, z := by
    have hco2 : Nat.Coprime q 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hqn2).symm
    have hco257 : Nat.Coprime q 257 := (hp257.coprime_iff_not_dvd.mpr hqn257).symm
    exact ((hco2.pow_right i).mul_right (hco257.pow_right j)).dvd_of_dvd_mul_left hq_dvd_rhs
  have hsq_vW : Squarefree (v * ∏ z ∈ W, z) := by
    have hsq_v : Squarefree v := hDsq.squarefree_of_dvd hvD
    have hsq_W : Squarefree (∏ z ∈ W, z) := by
      have haux : ∀ S : Finset ℕ, (∀ z ∈ S, z.Prime) → Squarefree (∏ z ∈ S, z) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | insert x t hx ih =>
            intro hp
            rw [Finset.prod_insert hx]
            have hxp := hp x (mem_insert_self x t)
            have hco : Nat.Coprime x (∏ z ∈ t, z) :=
              Nat.coprime_prod_right_iff.mpr fun z hz =>
                (Nat.coprime_primes hxp (hp z (mem_insert_of_mem hz))).mpr fun h => hx (h ▸ hz)
            exact (Nat.squarefree_mul hco).mpr ⟨hxp.squarefree, ih fun z hz => hp z (mem_insert_of_mem hz)⟩
      exact haux W fun z hz => (hWgood z hz).2.1
    have hco_vW : Nat.Coprime v (∏ z ∈ W, z) := by
      refine Nat.coprime_prod_right_iff.mpr fun z hz => ?_
      exact ((hWgood z hz).2.1.coprime_iff_not_dvd.mpr fun hzv => by
        have := hDlt z (hWgood z hz).2.1 (hzv.trans hvD)
        have := (hWgood z hz).1
        omega).symm
    exact (Nat.squarefree_mul hco_vW).mpr ⟨hsq_v, hsq_W⟩
  have hsq_q : Squarefree q := hsq_vW.squarefree_of_dvd hq_dvd_vW
  have hq_mod3 : q % 3 = 1 := by
    rw [squarefree_eq_prod_primeFactors hqne hsq_q]
    refine prod_primes_mod_three fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := (Nat.dvd_of_mem_primeFactors hp).trans hq_dvd_vW
    rcases hpp.dvd_mul.mp hpd with hpv | hpW
    · exact hDmod3 p hpp (hpv.trans hvD)
    · obtain ⟨z, hzW, hpz⟩ := hpp.prime.exists_mem_finset_dvd hpW
      have heqz := (Nat.prime_dvd_prime_iff_eq hpp (hWgood z hzW).2.1).mp hpz
      subst heqz
      have hz607 : 607 ≤ p := by have := (hWgood p hzW).1; omega
      have h6 := prime_mod_six_eq_one hz607 hpp (hWgood p hzW).2.2.1
      omega
  have hodd_sk : Odd (s + k) := by
    have hr6 := prime_mod_six_eq_one (by omega) hrp hrn3
    have hr1_3 : (r + 1) % 3 = 2 := by omega
    have h2pow : ∀ n : ℕ, 2 ^ (2 * n) % 3 = 1 := by
      intro n
      rw [pow_mul, Nat.pow_mod]
      norm_num
    by_contra hnot
    have hev : Even (s + k) := Nat.not_odd_iff_even.mp hnot
    obtain ⟨t, ht⟩ := hev
    have h2sk : (2 ^ s * 257 ^ k * q) % 3 = 1 := by
      have h257_3 : 257 ^ k % 3 = 2 ^ k % 3 := by
        rw [Nat.pow_mod, Nat.pow_mod]
      calc (2 ^ s * 257 ^ k * q) % 3
          = ((2 ^ s % 3 * (257 ^ k % 3)) % 3 * (q % 3)) % 3 := by
              rw [Nat.mul_mod, Nat.mul_mod (2 ^ s)]
        _ = ((2 ^ s % 3 * (2 ^ k % 3)) % 3 * 1) % 3 := by rw [h257_3, hq_mod3]
        _ = (2 ^ s * 2 ^ k) % 3 := by rw [mul_one, ← Nat.mul_mod, Nat.mod_mod]
        _ = 2 ^ (2 * t) % 3 := by rw [← pow_add, show s + k = 2 * t by omega]
        _ = 1 := h2pow t
    rw [heq] at hr1_3
    omega
  exact ⟨hs1, hodd_sk, heq, hsq_q, hq_mod3, hq_dvd_vW⟩

private theorem root_law {a i j u v D r : ℕ} {W : Finset ℕ}
    (ha : a % 16 = 8) (hrough : ∀ t : ℕ, t.Prime → t ∣ a / 8 → 61 ≤ t)
    (hvD : v ∣ D) (hDpos : 0 < D) (hDsq : Squarefree D)
    (hDmod3 : ∀ p : ℕ, p.Prime → p ∣ D → p % 3 = 1)
    (hDlt : ∀ p : ℕ, p.Prime → p ∣ D → p < 1783)
    (hWgood : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1)
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z))
    (hrW : r ∈ W) (hr_dvd : r ∣ 2 ^ a + 1) :
    let s := (r + 1).factorization 2
    let k := (r + 1).factorization 257
    let q := (r + 1) / (2 ^ s * 257 ^ k)
    s = 1 ∧ Even k ∧ r + 1 = 2 * 257 ^ k * q ∧ Squarefree q ∧ q % 24 = 1 ∧
      q ∣ v * ∏ z ∈ W, z ∧ (2 ≤ k → q = 1 → 4 ≤ k) ∧
      (∀ z ∈ W, ¬ r ∣ z + 1) ∧
      (∃ t : ℕ, t.Prime ∧ 61 ≤ t ∧ t ∣ a / 8 ∧ 16 * t ∣ r - 1) := by
  obtain ⟨hs1, hodd_sk, heq, hsq_q, hq_mod3, hq_dvd_vW⟩ :=
    cofactor_structure hvD hDsq hDmod3 hDlt hWgood hdyad hrW
  set s := (r + 1).factorization 2
  set k := (r + 1).factorization 257
  set q := (r + 1) / (2 ^ s * 257 ^ k)
  have hrp := (hWgood r hrW).2.1
  have hr1783 := (hWgood r hrW).1
  let : Fact r.Prime := ⟨hrp⟩
  have h2a_neg : (2 : ZMod r) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  set d := orderOf (2 : ZMod r)
  have hd_dvd_2a : d ∣ 2 * a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, h2a_neg]
    norm_num
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro hda
    have h1 : (2 : ZMod r) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hda
    have heq1 : (1 : ZMod r) = -1 := h1.symm.trans h2a_neg
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      have : (1 : ZMod r) + 1 = 0 := by rw [← add_neg_cancel (1 : ZMod r), ← heq1]
      rw [show ((2 : ℕ) : ZMod r) = (1 : ZMod r) + 1 by norm_num]
      exact this
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp h2z)
    omega
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, zero_dvd_iff] at hd_dvd_2a
    omega
  have h16_dvd_d : 16 ∣ d := by
    have hv2_ge : 4 ≤ d.factorization 2 := by
      by_contra hlt
      have hv2_le : d.factorization 2 ≤ 3 := by omega
      have hda : d ∣ a := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro p t hp hpt
        by_cases hp2 : p = 2
        · subst hp2
          have ht3 : t ≤ 3 := by
            have := (Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mp hpt
            omega
          exact (Nat.pow_dvd_pow 2 ht3).trans ⟨a / 8, by omega⟩
        · have hco : Nat.Coprime (p ^ t) 2 :=
            ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_left t
          exact hco.dvd_of_dvd_mul_left (hpt.trans hd_dvd_2a)
      exact hd_not_dvd_a hda
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hd_pos.ne').mpr hv2_ge
  obtain ⟨d', hd'⟩ := h16_dvd_d
  have hd'_dvd : d' ∣ a / 8 := by
    have h2a_eq : 2 * a = 16 * (a / 8) := by omega
    rw [hd', h2a_eq] at hd_dvd_2a
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 16)).mp hd_dvd_2a
  have hd'_gt1 : 1 < d' := by
    by_contra hle
    have hd1 : d' = 1 := by
      have : d' ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd'; omega
      omega
    have hd16 : d = 16 := by rw [hd', hd1, mul_one]
    have h216 : (2 : ZMod r) ^ 16 = 1 := by rw [← hd16]; exact pow_orderOf_eq_one _
    have hsub : ((65535 : ℕ) : ZMod r) = 0 := by
      have hcast : ((65535 : ℕ) : ZMod r) + 1 = (2 : ZMod r) ^ 16 := by
        rw [← Nat.cast_one, ← Nat.cast_add, show (65535 + 1 : ℕ) = 2 ^ 16 by norm_num,
          Nat.cast_pow, Nat.cast_ofNat]
      rw [h216] at hcast
      exact add_right_cancel (hcast.trans (zero_add 1).symm)
    have hr65535 : r ∣ 65535 := (ZMod.natCast_eq_zero_iff _ _).mp hsub
    have hr_le : r ≤ 257 := by
      have hfac : 65535 = 3 * 5 * 17 * 257 := by decide
      rw [hfac] at hr65535
      rcases hrp.dvd_mul.mp hr65535 with h1 | h2
      · rcases hrp.dvd_mul.mp h1 with h3 | h4
        · rcases hrp.dvd_mul.mp h3 with h5 | h6
          · exact (Nat.le_of_dvd (by decide) h5).trans (by decide)
          · exact (Nat.le_of_dvd (by decide) h6).trans (by decide)
        · exact (Nat.le_of_dvd (by decide) h4).trans (by decide)
      · exact Nat.le_of_dvd (by decide) h2
    omega
  set t := d'.minFac
  have htp : t.Prime := Nat.minFac_prime (by omega)
  have htd' : t ∣ d' := Nat.minFac_dvd d'
  have hta : t ∣ a / 8 := htd'.trans hd'_dvd
  have ht61 : 61 ≤ t := hrough t htp hta
  have hd_dvd_rm1 : d ∣ r - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    have h2ne : (2 : ZMod r) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0))
      omega
    exact ZMod.pow_card_sub_one_eq_one h2ne
  have h16t_dvd : 16 * t ∣ r - 1 :=
    (Nat.mul_dvd_mul_left 16 htd').trans (hd' ▸ hd_dvd_rm1)
  have h16_dvd : 16 ∣ r - 1 := (dvd_mul_right 16 t).trans h16t_dvd
  have hs_eq : s = 1 := by
    have hmod4 : (r + 1) % 4 = 2 := by omega
    have hnd4 : ¬ 2 ^ 2 ∣ r + 1 := by omega
    have hlt2 : s < 2 := by
      by_contra h2
      exact hnd4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : r + 1 ≠ 0)).mpr (by omega))
    omega
  have hk_even : Even k := by
    rw [hs_eq] at hodd_sk
    obtain ⟨m, hm⟩ := hodd_sk
    exact ⟨m, by omega⟩
  have heq' : r + 1 = 2 * 257 ^ k * q := by simpa [hs_eq] using heq
  have hq_mod24 : q % 24 = 1 := by
    have hr1_16 : (r + 1) % 16 = 2 := by omega
    have h257_16 : 257 ^ k % 16 = 1 := by
      rw [Nat.pow_mod, show 257 % 16 = 1 by decide, one_pow]
      rfl
    have h2q : (2 * q) % 16 = 2 := by
      calc (2 * q) % 16 = (2 * (257 ^ k % 16) * q) % 16 := by rw [h257_16, mul_one]
        _ = (2 * 257 ^ k * q) % 16 := by
            rw [Nat.mul_mod (2 * _), Nat.mul_mod 2, Nat.mul_mod (2 * 257 ^ k), Nat.mul_mod 2]
            simp
        _ = 2 := by rw [← heq']; exact hr1_16
    omega
  have hq1_k4 : 2 ≤ k → q = 1 → 4 ≤ k := by
    intro hk2 hq1
    by_contra hlt4
    obtain ⟨m, hm⟩ := hk_even
    have hk2eq : k = 2 := by omega
    rw [hk2eq, hq1, mul_one] at heq'
    have hr_val : r = 132097 := by omega
    subst hr_val
    rcases hrp.eq_one_or_self_of_dvd 7 ⟨18871, by decide⟩ with h | h <;> omega
  have hno_child : ∀ z ∈ W, ¬ r ∣ z + 1 := by
    intro z hzW hrz
    have hsq : r ^ 2 ∣ (2 ^ a + 1) * 2 ^ u * ∏ x ∈ W, (x + 1) := by
      have h1 : r ∣ ∏ x ∈ W, (x + 1) := hrz.trans (Finset.dvd_prod_of_mem (fun x => x + 1) hzW)
      rw [sq, mul_assoc]
      exact (mul_dvd_mul hr_dvd (h1.mul_left (2 ^ u)))
    rw [hdyad] at hsq
    have hvpos : 0 < v := Nat.pos_of_dvd_of_pos hvD hDpos
    have hprodW_pos : 0 < ∏ x ∈ W, x := Finset.prod_pos fun x hx => (hWgood x hx).2.1.pos
    have hr_rhs : (2 ^ i * 257 ^ j * v * ∏ x ∈ W, x).factorization r = 1 := by
      have hp257 : Nat.Prime 257 := by norm_num
      have h2r : (2 ^ i).factorization r = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply,
          Nat.factorization_eq_zero_of_not_dvd fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd; omega, smul_zero]
      have h257r : (257 ^ j).factorization r = 0 := by
        rw [Nat.factorization_pow, Finsupp.smul_apply,
          Nat.factorization_eq_zero_of_not_dvd fun hd => by
            have := (Nat.prime_dvd_prime_iff_eq hrp hp257).mp hd; omega, smul_zero]
      have hvr : v.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd => by
        have := hDlt r hrp (hd.trans hvD); omega
      have hWr : (∏ x ∈ W, x).factorization r = 1 := by
        rw [Nat.factorization_prod_apply (fun x hx => (hWgood x hx).2.1.ne_zero)]
        calc ∑ x ∈ W, x.factorization r
            = ∑ x ∈ W, (if x = r then 1 else 0) :=
              Finset.sum_congr rfl fun x hx => by
                rw [(hWgood x hx).2.1.factorization, Finsupp.single_apply]
          _ = 1 := by simp [hrW]
      rw [factorization_mul4 (by positivity) (by positivity) hvpos.ne' hprodW_pos.ne',
        h2r, h257r, hvr, hWr]
    have hge2 : 2 ≤ (2 ^ i * 257 ^ j * v * ∏ x ∈ W, x).factorization r :=
      (hrp.pow_dvd_iff_le_factorization (by positivity)).mp hsq
    omega
  exact ⟨hs_eq, hk_even, heq', hsq_q, hq_mod24, hq_dvd_vW, hq1_k4, hno_child,
    ⟨t, htp, ht61, hta, h16t_dvd⟩⟩

private theorem unique_parent_of_not_root {a i j u v D r : ℕ} {W : Finset ℕ}
    (hvD : v ∣ D) (hDpos : 0 < D) (hDlt : ∀ p : ℕ, p.Prime → p ∣ D → p < 1783)
    (hWgood : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime)
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z))
    (hrW : r ∈ W) (hr_not : ¬ r ∣ 2 ^ a + 1) :
    ∃! p, p ∈ W ∧ r ∣ p + 1 := by
  have hrp := (hWgood r hrW).2
  have hr1783 := (hWgood r hrW).1
  have hr_lhs : r ∣ (2 ^ a + 1) * 2 ^ u * ∏ z ∈ W, (z + 1) := by
    rw [hdyad]
    exact (Finset.dvd_prod_of_mem (fun z => z) hrW).mul_left _
  have hco : Nat.Coprime r ((2 ^ a + 1) * 2 ^ u) :=
    (hrp.coprime_iff_not_dvd.mpr hr_not).mul_right
      (((Nat.coprime_primes hrp Nat.prime_two).mpr (by omega)).pow_right u)
  have hr_prod : r ∣ ∏ z ∈ W, (z + 1) := hco.dvd_of_dvd_mul_left hr_lhs
  obtain ⟨p, hpW, hrp1⟩ := hrp.prime.exists_mem_finset_dvd hr_prod
  refine ⟨p, ⟨hpW, hrp1⟩, fun q ⟨hqW, hrq1⟩ => ?_⟩
  by_contra hne
  have hsq_prod : r ^ 2 ∣ ∏ z ∈ W, (z + 1) := by
    have hsplit : ∏ z ∈ W, (z + 1) = (p + 1) * ((q + 1) * ∏ z ∈ (W.erase p).erase q, (z + 1)) := by
      rw [← Finset.mul_prod_erase W (fun z => z + 1) hpW,
        ← Finset.mul_prod_erase (W.erase p) (fun z => z + 1) (mem_erase.mpr ⟨hne, hqW⟩)]
    rw [hsplit, sq, ← mul_assoc]
    exact (mul_dvd_mul hrp1 hrq1).mul_right _
  have hsq : r ^ 2 ∣ 2 ^ i * 257 ^ j * v * ∏ z ∈ W, z := by
    rw [← hdyad]
    exact hsq_prod.mul_left _
  have hvpos : 0 < v := Nat.pos_of_dvd_of_pos hvD hDpos
  have hprodW_pos : 0 < ∏ x ∈ W, x := Finset.prod_pos fun x hx => (hWgood x hx).2.pos
  have hr_rhs : (2 ^ i * 257 ^ j * v * ∏ x ∈ W, x).factorization r = 1 := by
    have hp257 : Nat.Prime 257 := by norm_num
    have h2r : (2 ^ i).factorization r = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        Nat.factorization_eq_zero_of_not_dvd fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp hd; omega, smul_zero]
    have h257r : (257 ^ j).factorization r = 0 := by
      rw [Nat.factorization_pow, Finsupp.smul_apply,
        Nat.factorization_eq_zero_of_not_dvd fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hrp hp257).mp hd; omega, smul_zero]
    have hvr : v.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd => by
      have := hDlt r hrp (hd.trans hvD); omega
    have hWr : (∏ x ∈ W, x).factorization r = 1 := by
      rw [Nat.factorization_prod_apply (fun x hx => (hWgood x hx).2.ne_zero)]
      calc ∑ x ∈ W, x.factorization r
          = ∑ x ∈ W, (if x = r then 1 else 0) :=
            Finset.sum_congr rfl fun x hx => by
              rw [(hWgood x hx).2.factorization, Finsupp.single_apply]
        _ = 1 := by simp [hrW]
    rw [factorization_mul4 (by positivity) (by positivity) hvpos.ne' hprodW_pos.ne',
      h2r, h257r, hvr, hWr]
  have hge2 : 2 ≤ (2 ^ i * 257 ^ j * v * ∏ x ∈ W, x).factorization r :=
    (hrp.pow_dvd_iff_le_factorization (by positivity)).mp hsq
  omega

private theorem ancestor_chain {a i j u v D : ℕ} {W : Finset ℕ}
    (hvD : v ∣ D) (hDpos : 0 < D) (hDlt : ∀ p : ℕ, p.Prime → p ∣ D → p < 1783)
    (hWgood : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime)
    (hdyad : (2 ^ a + 1) * 2 ^ u * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v * (∏ z ∈ W, z)) :
    ∀ n : ℕ, ∀ r ∈ W, (W.filter (fun z => r < z)).card ≤ n →
      ∃ (m : ℕ) (c : ℕ → ℕ), c 0 = r ∧ (∀ t ≤ m, c t ∈ W) ∧
        (∀ t < m, c t ∣ c (t + 1) + 1) ∧ c m ∣ 2 ^ a + 1 ∧ 2 ^ m * (r - 1) ≤ c m - 1 := by
  intro n
  induction n with
  | zero =>
      intro r hrW hcard
      by_cases hroot : r ∣ 2 ^ a + 1
      · exact ⟨0, fun _ => r, rfl, fun _ _ => hrW, fun _ ht => (Nat.not_lt_zero _ ht).elim, hroot, by simp⟩
      · obtain ⟨p, ⟨hpW, hrp1⟩, _⟩ := unique_parent_of_not_root hvD hDpos hDlt hWgood hdyad hrW hroot
        have hrp := (hWgood r hrW).2
        have hpp := (hWgood p hpW).2
        have hr1783 := (hWgood r hrW).1
        have hp1783 := (hWgood p hpW).1
        have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
        have h2r : 2 * r ∣ p + 1 :=
          ((Nat.coprime_primes Nat.prime_two hrp).mpr (by omega)).mul_dvd_of_dvd_of_dvd (by omega) hrp1
        have hrltp : r < p := by
          have := Nat.le_of_dvd (Nat.succ_pos p) h2r
          omega
        have hmem : p ∈ W.filter (fun z => r < z) := mem_filter.mpr ⟨hpW, hrltp⟩
        have hpos : 0 < (W.filter (fun z => r < z)).card := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
  | succ n ih =>
      intro r hrW hcard
      by_cases hroot : r ∣ 2 ^ a + 1
      · exact ⟨0, fun _ => r, rfl, fun _ _ => hrW, fun _ ht => (Nat.not_lt_zero _ ht).elim, hroot, by simp⟩
      · obtain ⟨p, ⟨hpW, hrp1⟩, _⟩ := unique_parent_of_not_root hvD hDpos hDlt hWgood hdyad hrW hroot
        have hrp := (hWgood r hrW).2
        have hpp := (hWgood p hpW).2
        have hr1783 := (hWgood r hrW).1
        have hp1783 := (hWgood p hpW).1
        have hodd_p : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
        have h2r : 2 * r ∣ p + 1 :=
          ((Nat.coprime_primes Nat.prime_two hrp).mpr (by omega)).mul_dvd_of_dvd_of_dvd (by omega) hrp1
        have h2rle : 2 * r ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2r
        have hrltp : r < p := by omega
        have hss : W.filter (fun z => p < z) ⊂ W.filter (fun z => r < z) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
          · obtain ⟨hzW, hzp⟩ := mem_filter.mp hz
            exact mem_filter.mpr ⟨hzW, lt_trans hrltp hzp⟩
          · have hp_in : p ∈ W.filter (fun z => r < z) := mem_filter.mpr ⟨hpW, hrltp⟩
            rw [← heq] at hp_in
            exact lt_irrefl p (mem_filter.mp hp_in).2
        have hlt_card : (W.filter (fun z => p < z)).card < (W.filter (fun z => r < z)).card :=
          Finset.card_lt_card hss
        obtain ⟨m', c', hc0, hcmem, hcstep, hcroot, hcgrow⟩ := ih p hpW (by omega)
        refine ⟨m' + 1, fun t => match t with | 0 => r | t + 1 => c' t, rfl, ?_, ?_, hcroot, ?_⟩
        · intro t ht
          cases t with
          | zero => exact hrW
          | succ t => exact hcmem t (by omega)
        · intro t ht
          cases t with
          | zero => simpa [hc0] using hrp1
          | succ t => exact hcstep t (by omega)
        · calc 2 ^ (m' + 1) * (r - 1) = 2 ^ m' * (2 * (r - 1)) := by rw [pow_succ]; ring
            _ ≤ 2 ^ m' * (p - 1) := Nat.mul_le_mul_left _ (by omega)
            _ ≤ c' m' - 1 := hcgrow

/- ### Part 5: Unified branch assembly for 607 and 991 -/

private theorem sum_erase_of_not_dvd257 {S : Finset ℕ} {p₀ : ℕ} (hnd : ¬ 257 ∣ p₀ + 1) :
    ∑ z ∈ S.erase p₀, (z + 1).factorization 257 = ∑ z ∈ S, (z + 1).factorization 257 := by
  by_cases hp : p₀ ∈ S
  · have hz : (p₀ + 1).factorization 257 = 0 := Nat.factorization_eq_zero_of_not_dvd hnd
    have := Finset.add_sum_erase S (fun z => (z + 1).factorization 257) hp
    omega
  · rw [Finset.erase_eq_of_notMem hp]

end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨V₁, hH1⟩ ⟨V₂, hH2⟩ ⟨V₃, hH3⟩ ⟨V₄, hH4⟩
  refine ⟨max 1 (max V₁ (max V₂ (max V₃ V₄))), ?_⟩
  intro a e i j R U ha hUR ha488 hn257 hrough hepos he1024 h8ja heR hj178 hchoice hRgood hjU hglob halloc r hrU
  by_cases hk1 : (r + 1).factorization 257 ≤ 1
  · exact hk1.trans (le_max_left _ _)
  have hk2 : 2 ≤ (r + 1).factorization 257 := by omega
  obtain ⟨u, v, huv, hdyad⟩ := halloc
  obtain ⟨hn19a, hn31a, hn223a, hn607a, hn991a⟩ := fixed_not_dvd_two_pow ha
  obtain ⟨hn19e, hn31e, hn223e, hn607e, hn991e⟩ := fixed_not_dvd_257_pow he1024
  rcases hchoice with ⟨h607R, _⟩ | ⟨_, h991R⟩
  · -- Case 607 ∈ R
    set T := R.erase 607
    set W := U.erase 607
    have hWT : W ⊆ T := fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1, hUR (mem_of_mem_erase hz)⟩
    have hrne607 : r ≠ 607 := by
      intro heq; subst heq
      have : (607 + 1).factorization 257 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    have hrW : r ∈ W := mem_erase.mpr ⟨hrne607, hrU⟩
    have hglobT := strip_global h607R (by decide : 607 + 1 = 32 * 19)
      (by decide : 131347 * 607 = 4196191 * 19) (by decide) hglob
    have hTpos : ∀ z ∈ T, 0 < z := fun z hz => (hRgood z (mem_of_mem_erase hz)).2.1.pos
    have hTgt3 : ∀ z ∈ T, 3 < z ∧ z.Prime := fun z hz =>
      ⟨by have := (hRgood z (mem_of_mem_erase hz)).1; omega, (hRgood z (mem_of_mem_erase hz)).2.1⟩
    have hwin : ∀ z ∈ T, (∀ t ∈ T, z ≤ t) → z < 16384 → z ∈ ([3967, 4111, 8191] : List ℕ) := by
      intro z hz hmin hlt
      have hgap := gap_prime hTpos hglobT z hz
      obtain ⟨s, k, d, hs, hk, hdD, hdle, heq⟩ := min_prime_factor_split hTgt3 hglobT hz hmin hlt
      have hd_all := dvd_prod_three_primes (by norm_num : Nat.Prime 31)
        (by norm_num : Nat.Prime 223) (by norm_num : Nat.Prime 607)
        (by simpa [show 31 * 223 * 607 = 4196191 by decide] using hdD)
      have hd_mem : d ∈ ([1, 31, 223, 607, 6913] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_all ⊢
        rcases hd_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | omega
      have htab := sieve607_table ⟨s, hs⟩ ⟨k, hk⟩ d hd_mem (by dsimp only; omega)
        (by dsimp only; rw [← heq, show z + 1 - 1 = z by omega]; exact hgap)
      rw [← heq, show z + 1 - 1 = z by omega] at htab
      exact htab.resolve_right (not_not.mpr (hRgood z (mem_of_mem_erase hz)).2.1)
    have hT3967 : ∀ z ∈ T, 3967 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1 := by
      intro z hz
      refine ⟨?_, (hRgood z (mem_of_mem_erase hz)).2⟩
      have hne : T.Nonempty := ⟨z, hz⟩
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hmle : ∀ t ∈ T, m ≤ t := fun t ht => Finset.min'_le T t ht
      by_cases hlt : m < 16384
      · have hmL := hwin m hmT hmle hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmL
        have hm3967 : 3967 ≤ m := by rcases hmL with h | h | h <;> omega
        exact hm3967.trans (hmle z hz)
      · exact (by omega : 3967 ≤ m).trans (hmle z hz)
    have h607iff : 607 ∈ U ↔ 19 ∣ v :=
      mem_U_iff_dvd_v hUR h607R (by decide) (by norm_num) (by decide) (by decide) (by decide)
        (by decide) hRgood hn19a hglob hdyad
    have ⟨u', v', huv', hdyadW⟩ : ∃ u' v' : ℕ,
        (u', v') ∈ ([(0, 1), (10, 607), (8, 223), (5, 31), (18, 607 * 223),
          (15, 607 * 31), (13, 223 * 31), (23, 4196191)] : List (ℕ × ℕ)) ∧
        (2 ^ a + 1) * 2 ^ u' * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v' * (∏ z ∈ W, z) := by
      by_cases h607U : 607 ∈ U
      · have hd19 : 19 ∣ v := h607iff.mp h607U
        refine ⟨u + 5, v / 19 * 607, ?_, strip_dyadic_mem h607U (by decide) hd19 (by decide) hdyad⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | decide | exact absurd hd19 (by decide)
      · have hnd19 : ¬ 19 ∣ v := mt h607iff.mpr h607U
        refine ⟨u, v, ?_, by simpa [W, Finset.erase_eq_of_notMem h607U] using hdyad⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | decide | exact absurd (by decide) hnd19
    have hu'23 : u' ≤ 23 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv'
      rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hv'D : v' ∣ 4196191 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv'
      rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have heT : e = 1 + ∑ z ∈ T, (z + 1).factorization 257 := by
      simpa only [T, sum_erase_of_not_dvd257 (by decide : ¬ 257 ∣ 607 + 1)] using heR
    have hjW : j = 1 + ∑ z ∈ W, (z + 1).factorization 257 := by
      simpa only [W, sum_erase_of_not_dvd257 (by decide : ¬ 257 ∣ 607 + 1)] using hjU
    obtain ⟨hje, hui, hia, hej, hiW, haiV, hcomp, hlog, hgap⟩ :=
      budgets_and_companion (by omega) he1024 hWT hu'23 hv'D (by decide) (by decide) (by decide)
        heT hjW (fun z hz => ⟨by have := (hT3967 z hz).1; omega, (hT3967 z hz).2.1⟩) hglobT hdyadW
    have hDprimes : ∀ q : ℕ, q.Prime → q ∣ 4196191 → q = 31 ∨ q = 223 ∨ q = 607 := by
      intro q hqp hqd
      have hfac : 4196191 = 31 * 223 * 607 := by decide
      rw [hfac] at hqd
      rcases hqp.dvd_mul.mp hqd with h1 | h2
      · rcases hqp.dvd_mul.mp h1 with h3 | h4
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2))
    have hDsq : Squarefree 4196191 := by
      have hfac : 4196191 = 31 * (223 * 607) := by decide
      rw [hfac]
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 31).squarefree,
        (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 223).squarefree,
          (by norm_num : Nat.Prime 607).squarefree⟩⟩
    have hDmod3 : ∀ p : ℕ, p.Prime → p ∣ 4196191 → p % 3 = 1 := fun p hp hd => by
      rcases hDprimes p hp hd with rfl | rfl | rfl <;> decide
    have hDlt : ∀ p : ℕ, p.Prime → p ∣ 4196191 → p < 1783 := fun p hp hd => by
      rcases hDprimes p hp hd with rfl | rfl | rfl <;> decide
    have hDna : ∀ q : ℕ, q.Prime → q ∣ 4196191 → ¬ q ∣ 2 ^ a + 1 := fun q hq hd => by
      rcases hDprimes q hq hd with rfl | rfl | rfl
      · exact hn31a
      · exact hn223a
      · exact hn607a
    have hDne : ∀ q : ℕ, q.Prime → q ∣ 4196191 → ¬ q ∣ 257 ^ e + 1 := fun q hq hd => by
      rcases hDprimes q hq hd with rfl | rfl | rfl
      · exact hn31e
      · exact hn223e
      · exact hn607e
    have hW1783 : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1 :=
      fun z hz => ⟨by have := (hT3967 z (hWT hz)).1; omega, (hT3967 z (hWT hz)).2⟩
    have hV1783 : ∀ z ∈ T \ W, 1783 ≤ z ∧ z.Prime :=
      fun z hz => ⟨by have := (hT3967 z (mem_sdiff.mp hz).1).1; omega, (hT3967 z (mem_sdiff.mp hz).1).2.1⟩
    have hseedA := dyadic_seed_factorization ha hn257 hv'D (by decide) hDna
      (fun z hz => ⟨(hW1783 z hz).1, (hW1783 z hz).2.1⟩) hdyadW
    have hseedE := companion_seed_factorization he1024 hv'D (by decide) hDne hV1783 hcomp
    have hr528 := sq_257_lower_bound (hW1783 r hrW).2.1 (hW1783 r hrW).2.2.1 hk2 (by have := (hW1783 r hrW).1; omega)
    by_cases hroot : r ∣ 2 ^ a + 1
    · obtain ⟨hs1, hkeven, hreq, hqsq, hq24, hqdvd, hq1k4, hnochild, hta⟩ :=
        root_law ha hrough hv'D (by decide) hDsq hDmod3 hDlt hW1783 hdyadW hrW hroot
      have hres := hH1 a e i j u' v' r T W ha hWT ha488 hn257 hrough hepos he1024 h8ja hj178 hje
        hui hia heT hjW hej hiW haiV hlog hgap hT3967 hwin huv' hglobT hdyadW hcomp hseedA hseedE
        hrW hr528 hk2 hroot hs1 hkeven hreq hqsq hq24 hqdvd (hq1k4 hk2) hnochild hta
      exact hres.trans ((le_max_left _ _).trans (le_max_right _ _))
    · obtain ⟨hs1, hodd_sk, hreq, hqsq, hq3, hqdvd⟩ :=
        cofactor_structure hv'D hDsq hDmod3 hDlt hW1783 hdyadW hrW
      have hup := unique_parent_of_not_root hv'D (by decide) hDlt
        (fun z hz => ⟨(hW1783 z hz).1, (hW1783 z hz).2.1⟩) hdyadW hrW hroot
      obtain ⟨m, c, hc0, hcmem, hcstep, hcroot, hcgrow⟩ :=
        ancestor_chain hv'D (by decide) hDlt (fun z hz => ⟨(hW1783 z hz).1, (hW1783 z hz).2.1⟩)
          hdyadW (W.filter (fun z => r < z)).card r hrW le_rfl
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, hc0] at hcroot
        exact hroot hcroot
      obtain ⟨hcm_s, hcm_k, _, _, _, _, _, _, hcm_t⟩ :=
        root_law ha hrough hv'D (by decide) hDsq hDmod3 hDlt hW1783 hdyadW (hcmem m le_rfl) hcroot
      have hres := hH2 a e i j u' v' r T W ha hWT ha488 hn257 hrough hepos he1024 h8ja hj178 hje
        hui hia heT hjW hej hiW haiV hlog hgap hT3967 hwin huv' hglobT hdyadW hcomp hseedA hseedE
        hrW hr528 hk2 hroot hs1 hodd_sk hreq hqsq hq3 hqdvd hup
        ⟨m, c, hm1, hc0, hcmem, hcstep, hcroot, hcgrow, hcm_s, hcm_k, hcm_t⟩
      exact hres.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- Case 991 ∈ R
    set T := R.erase 991
    set W := U.erase 991
    have hWT : W ⊆ T := fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1, hUR (mem_of_mem_erase hz)⟩
    have hrne991 : r ≠ 991 := by
      intro heq; subst heq
      have : (991 + 1).factorization 257 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
      omega
    have hrW : r ∈ W := mem_erase.mpr ⟨hrne991, hrU⟩
    have hglobT := strip_global h991R (by decide : 991 + 1 = 32 * 31)
      (by decide : 131347 * 991 = 4198867 * 31) (by decide) hglob
    have hTpos : ∀ z ∈ T, 0 < z := fun z hz => (hRgood z (mem_of_mem_erase hz)).2.1.pos
    have hTgt3 : ∀ z ∈ T, 3 < z ∧ z.Prime := fun z hz =>
      ⟨by have := (hRgood z (mem_of_mem_erase hz)).1; omega, (hRgood z (mem_of_mem_erase hz)).2.1⟩
    have hwin : ∀ z ∈ T, (∀ t ∈ T, z ≤ t) → z < 16384 → z ∈ ([1783, 4111, 7927, 8191] : List ℕ) := by
      intro z hz hmin hlt
      have hgap := gap_prime hTpos hglobT z hz
      obtain ⟨s, k, d, hs, hk, hdD, hdle, heq⟩ := min_prime_factor_split hTgt3 hglobT hz hmin hlt
      have hd_all := dvd_prod_three_primes (by norm_num : Nat.Prime 19)
        (by norm_num : Nat.Prime 223) (by norm_num : Nat.Prime 991)
        (by simpa [show 19 * 223 * 991 = 4198867 by decide] using hdD)
      have hd_mem : d ∈ ([1, 19, 223, 991, 4237] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_all ⊢
        rcases hd_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | omega
      have htab := sieve991_table ⟨s, hs⟩ ⟨k, hk⟩ d hd_mem (by dsimp only; omega)
        (by dsimp only; rw [← heq, show z + 1 - 1 = z by omega]; exact hgap)
      rw [← heq, show z + 1 - 1 = z by omega] at htab
      exact htab.resolve_right (not_not.mpr (hRgood z (mem_of_mem_erase hz)).2.1)
    have hT1783 : ∀ z ∈ T, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1 := by
      intro z hz
      refine ⟨?_, (hRgood z (mem_of_mem_erase hz)).2⟩
      have hne : T.Nonempty := ⟨z, hz⟩
      set m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hmle : ∀ t ∈ T, m ≤ t := fun t ht => Finset.min'_le T t ht
      by_cases hlt : m < 16384
      · have hmL := hwin m hmT hmle hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmL
        have hm1783 : 1783 ≤ m := by rcases hmL with h | h | h | h <;> omega
        exact hm1783.trans (hmle z hz)
      · exact (by omega : 1783 ≤ m).trans (hmle z hz)
    have h991iff : 991 ∈ U ↔ 31 ∣ v :=
      mem_U_iff_dvd_v hUR h991R (by decide) (by norm_num) (by decide) (by decide) (by decide)
        (by decide) hRgood hn31a hglob hdyad
    have ⟨u', v', huv', hdyadW⟩ : ∃ u' v' : ℕ,
        (u', v') ∈ ([(0, 1), (5, 19), (8, 223), (10, 991), (13, 19 * 223),
          (15, 19 * 991), (18, 223 * 991), (23, 4198867)] : List (ℕ × ℕ)) ∧
        (2 ^ a + 1) * 2 ^ u' * (∏ z ∈ W, (z + 1)) = 2 ^ i * 257 ^ j * v' * (∏ z ∈ W, z) := by
      by_cases h991U : 991 ∈ U
      · have hd31 : 31 ∣ v := h991iff.mp h991U
        refine ⟨u + 5, v / 31 * 991, ?_, strip_dyadic_mem h991U (by decide) hd31 (by decide) hdyad⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | decide | exact absurd hd31 (by decide)
      · have hnd31 : ¬ 31 ∣ v := mt h991iff.mpr h991U
        refine ⟨u, v, ?_, by simpa [W, Finset.erase_eq_of_notMem h991U] using hdyad⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          first | decide | exact absurd (by decide) hnd31
    have hu'23 : u' ≤ 23 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv'
      rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hv'D : v' ∣ 4198867 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at huv'
      rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have heT : e = 1 + ∑ z ∈ T, (z + 1).factorization 257 := by
      simpa only [T, sum_erase_of_not_dvd257 (by decide : ¬ 257 ∣ 991 + 1)] using heR
    have hjW : j = 1 + ∑ z ∈ W, (z + 1).factorization 257 := by
      simpa only [W, sum_erase_of_not_dvd257 (by decide : ¬ 257 ∣ 991 + 1)] using hjU
    obtain ⟨hje, hui, hia, hej, hiW, haiV, hcomp, hlog, hgap⟩ :=
      budgets_and_companion (by omega) he1024 hWT hu'23 hv'D (by decide) (by decide) (by decide)
        heT hjW (fun z hz => ⟨by have := (hT1783 z hz).1; omega, (hT1783 z hz).2.1⟩) hglobT hdyadW
    have hDprimes : ∀ q : ℕ, q.Prime → q ∣ 4198867 → q = 19 ∨ q = 223 ∨ q = 991 := by
      intro q hqp hqd
      have hfac : 4198867 = 19 * 223 * 991 := by decide
      rw [hfac] at hqd
      rcases hqp.dvd_mul.mp hqd with h1 | h2
      · rcases hqp.dvd_mul.mp h1 with h3 | h4
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h3)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h4))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp h2))
    have hDsq : Squarefree 4198867 := by
      have hfac : 4198867 = 19 * (223 * 991) := by decide
      rw [hfac]
      refine (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 19).squarefree,
        (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 223).squarefree,
          (by norm_num : Nat.Prime 991).squarefree⟩⟩
    have hDmod3 : ∀ p : ℕ, p.Prime → p ∣ 4198867 → p % 3 = 1 := fun p hp hd => by
      rcases hDprimes p hp hd with rfl | rfl | rfl <;> decide
    have hDlt : ∀ p : ℕ, p.Prime → p ∣ 4198867 → p < 1783 := fun p hp hd => by
      rcases hDprimes p hp hd with rfl | rfl | rfl <;> decide
    have hDna : ∀ q : ℕ, q.Prime → q ∣ 4198867 → ¬ q ∣ 2 ^ a + 1 := fun q hq hd => by
      rcases hDprimes q hq hd with rfl | rfl | rfl
      · exact hn19a
      · exact hn223a
      · exact hn991a
    have hDne : ∀ q : ℕ, q.Prime → q ∣ 4198867 → ¬ q ∣ 257 ^ e + 1 := fun q hq hd => by
      rcases hDprimes q hq hd with rfl | rfl | rfl
      · exact hn19e
      · exact hn223e
      · exact hn991e
    have hW1783 : ∀ z ∈ W, 1783 ≤ z ∧ z.Prime ∧ ¬ 3 ∣ z + 1 ∧ ¬ 5 ∣ z + 1 ∧ ¬ 7 ∣ z + 1 :=
      fun z hz => hT1783 z (hWT hz)
    have hV1783 : ∀ z ∈ T \ W, 1783 ≤ z ∧ z.Prime :=
      fun z hz => ⟨(hT1783 z (mem_sdiff.mp hz).1).1, (hT1783 z (mem_sdiff.mp hz).1).2.1⟩
    have hseedA := dyadic_seed_factorization ha hn257 hv'D (by decide) hDna
      (fun z hz => ⟨(hW1783 z hz).1, (hW1783 z hz).2.1⟩) hdyadW
    have hseedE := companion_seed_factorization he1024 hv'D (by decide) hDne hV1783 hcomp
    have hr528 := sq_257_lower_bound (hW1783 r hrW).2.1 (hW1783 r hrW).2.2.1 hk2 (by have := (hW1783 r hrW).1; omega)
    by_cases hroot : r ∣ 2 ^ a + 1
    · obtain ⟨hs1, hkeven, hreq, hqsq, hq24, hqdvd, hq1k4, hnochild, hta⟩ :=
        root_law ha hrough hv'D (by decide) hDsq hDmod3 hDlt hW1783 hdyadW hrW hroot
      have hres := hH3 a e i j u' v' r T W ha hWT ha488 hn257 hrough hepos he1024 h8ja hj178 hje
        hui hia heT hjW hej hiW haiV hlog hgap hT1783 hwin huv' hglobT hdyadW hcomp hseedA hseedE
        hrW hr528 hk2 hroot hs1 hkeven hreq hqsq hq24 hqdvd (hq1k4 hk2) hnochild hta
      exact hres.trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))
    · obtain ⟨hs1, hodd_sk, hreq, hqsq, hq3, hqdvd⟩ :=
        cofactor_structure hv'D hDsq hDmod3 hDlt hW1783 hdyadW hrW
      have hup := unique_parent_of_not_root hv'D (by decide) hDlt
        (fun z hz => ⟨(hW1783 z hz).1, (hW1783 z hz).2.1⟩) hdyadW hrW hroot
      obtain ⟨m, c, hc0, hcmem, hcstep, hcroot, hcgrow⟩ :=
        ancestor_chain hv'D (by decide) hDlt (fun z hz => ⟨(hW1783 z hz).1, (hW1783 z hz).2.1⟩)
          hdyadW (W.filter (fun z => r < z)).card r hrW le_rfl
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, hc0] at hcroot
        exact hroot hcroot
      obtain ⟨hcm_s, hcm_k, _, _, _, _, _, _, hcm_t⟩ :=
        root_law ha hrough hv'D (by decide) hDsq hDmod3 hDlt hW1783 hdyadW (hcmem m le_rfl) hcroot
      have hres := hH4 a e i j u' v' r T W ha hWT ha488 hn257 hrough hepos he1024 h8ja hj178 hje
        hui hia heT hjW hej hiW haiV hlog hgap hT1783 hwin huv' hglobT hdyadW hcomp hseedA hseedE
        hrW hr528 hk2 hroot hs1 hodd_sk hreq hqsq hq3 hqdvd hup
        ⟨m, c, hm1, hc0, hcmem, hcstep, hcroot, hcgrow, hcm_s, hcm_k, hcm_t⟩
      exact hres.trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H1_R1_H3_R1
