import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Quantitative Zsigmondy Cutoff (`R3`) for `Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H1.R1.H1`

Unconditionally settles `n.factorization 2 <= 9` (`D1.card <= 1`) by combining:
1. `five_le_two_val`: `4 <= S.card` forces `5 <= n.factorization 2` via `small_two_exponent`.
2. `card_le_one_of_le_nine`: any two distinct primitive odd prime divisors `p1 < p2` of
   `2^a + 1` with `2 * a | p_i - 1` satisfy `(2 * a + 1) * (4 * a + 1) <= p1 * p2 <= 2^a + 1`,
   which fails for all `5 <= a <= 9`.

Splits the remaining `10 <= n.factorization 2` regime into:
- `H1`: the bounded finite-range window `10 <= a` and `a <= 19`.
- `H2`: the asymptotic core `20 <= a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3

/-- When `4 <= S.card`, any unitary perfect number satisfies `5 <= n.factorization 2`. -/
theorem five_le_two_val {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS4 : 4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card) :
    5 ≤ n.factorization 2 := by
  by_contra hlt
  have ha : n.factorization 2 < 5 := by omega
  have hsmall := OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn ha
  have hn180 : n ∣ 2 ^ 2 * 3 ^ 2 * 5 := by
    rcases hsmall with rfl | rfl | rfl <;> decide
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ ({3, 5} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpf, hp2, _⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpd : p ∣ 2 ^ 2 * 3 ^ 2 * 5 := (Nat.dvd_of_mem_primeFactors hpf).trans hn180
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (hpp.dvd_mul.mp hpd) with h23 | h5
    · rcases (hpp.dvd_mul.mp h23) with h2 | h3
      · exfalso
        exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hpp.dvd_of_dvd_pow h2)).resolve_left hpp.ne_one)
      · left
        exact ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp (hpp.dvd_of_dvd_pow h3)).resolve_left hpp.ne_one
    · right
      exact ((Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp h5).resolve_left hpp.ne_one
  have hcard := Finset.card_le_card hsub
  have hcard2 : ({3, 5} : Finset ℕ).card ≤ 2 := by decide
  omega

/-- For `5 <= a <= 9`, at most one primitive odd prime divisor of `2^a + 1` lies in `R`. -/
theorem card_le_one_of_le_nine {n : ℕ} (h5 : 5 ≤ n.factorization 2) (h9 : n.factorization 2 ≤ 9) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)).card ≤ 1 := by
  dsimp only
  set a := n.factorization 2
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set D1 := R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)
  by_contra hgt
  have h1lt : 1 < D1.card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
  have hpair : ∃ p₁ ∈ D1, ∃ p₂ ∈ D1, p₁ < p₂ := by
    rcases lt_or_gt_of_ne huv with hlt | hgt'
    · exact ⟨u, hu, v, hv, hlt⟩
    · exact ⟨v, hv, u, hu, hgt'⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, hlt⟩ := hpair
  obtain ⟨hp₁R, hd₁, _, h2a₁⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hp₂R, hd₂, _, h2a₂⟩ := Finset.mem_filter.mp hp₂
  obtain ⟨hp₁f, hp₁2, _⟩ := Finset.mem_filter.mp hp₁R
  obtain ⟨hp₂f, hp₂2, _⟩ := Finset.mem_filter.mp hp₂R
  have hp₁p : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁f
  have hp₂p : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂f
  have hp₁_ge3 : 3 ≤ p₁ := by have := hp₁p.two_le; omega
  have hp₂_ge3 : 3 ≤ p₂ := by have := hp₂p.two_le; omega
  have hle₁ : 2 * a ≤ p₁ - 1 := Nat.le_of_dvd (by omega) h2a₁
  have hsub_dvd : 2 * a ∣ (p₂ - 1) - (p₁ - 1) := Nat.dvd_sub h2a₂ h2a₁
  have hsub_pos : 0 < (p₂ - 1) - (p₁ - 1) := by omega
  have hle_diff : 2 * a ≤ (p₂ - 1) - (p₁ - 1) := Nat.le_of_dvd hsub_pos hsub_dvd
  have h2a1 : 2 * a + 1 ≤ p₁ := by omega
  have h4a1 : 4 * a + 1 ≤ p₂ := by omega
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁p hp₂p).mpr hlt.ne
  have hmul_dvd : p₁ * p₂ ∣ 2 ^ a + 1 := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hmul_le : p₁ * p₂ ≤ 2 ^ a + 1 := Nat.le_of_dvd (Nat.succ_pos _) hmul_dvd
  have hbound : (2 * a + 1) * (4 * a + 1) ≤ 2 ^ a + 1 :=
    (Nat.mul_le_mul h2a1 h4a1).trans hmul_le
  interval_cases a <;> omega

/-- Bounded 2-adic window (`H1`): `10 <= a <= 19` bounds the primitive divisor count by `K1`. -/
def H1 : Prop :=
  ∃ K1 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    10 ≤ a → a ≤ 19 → 4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)).card ≤ K1

/-- Asymptotic 2-adic regime (`H2`): `20 <= a` bounds the primitive divisor count by `K2`. -/
def H2 : Prop :=
  ∃ K2 : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    20 ≤ a → 4 ≤ S.card →
    (R.filter (fun p => p ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod p) = 2 * a ∧ 2 * a ∣ p - 1)).card ≤ K2

/-- Unconditionally settles `a <= 9` (`card <= 1`) and combines `K1` and `K2`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K1, hK1⟩ ⟨K2, hK2⟩
  refine ⟨max 1 (max K1 K2), fun n hn => ?_⟩
  dsimp only
  intro hS4
  have h5 : 5 ≤ n.factorization 2 := five_le_two_val hn hS4
  by_cases h9 : n.factorization 2 ≤ 9
  · exact (card_le_one_of_le_nine h5 h9).trans (le_max_left 1 _)
  · have h10 : 10 ≤ n.factorization 2 := by omega
    by_cases h19 : n.factorization 2 ≤ 19
    · exact (hK1 n hn h10 h19 hS4).trans ((le_max_left K1 K2).trans (le_max_right 1 _))
    · have h20 : 20 ≤ n.factorization 2 := by omega
      exact (hK2 n hn h20 hS4).trans ((le_max_right K1 K2).trans (le_max_right 1 _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H1_R3
