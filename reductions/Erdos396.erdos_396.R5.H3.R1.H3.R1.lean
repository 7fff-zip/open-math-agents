import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1
import Mathlib.Tactic

-- Reduction Erdos396.erdos_396.R5.H3.R1.H3.R1 of step Erdos396.erdos_396.R5.H3.R1.H3
-- Credit: @JustinFleenor

/-!
# Quotient Base-`p` Upper-Half Digit Carry Equivalence and Exponential `(2 / 3) ^ R` Loss Compression

Reduces `OMA.R_Erdos396_erdos_396_R5_H3_R1.H3` (the medium/large prime digit-sieve core on
`n = B! ^ ((k + 1) ^ 2) * (t + 1) - 1`) by:
1. Unconditionally proving (`quotient_digit_eq` and `carry_of_upper_base_digit`) that whenever
   `p ∣ n - i` (`i ≤ k < p`, `p ≥ 3`), every upper-half base-`p` digit
   `p < 2 * ((((n - i) / p) / p ^ r) % p)` of the exact quotient `(n - i) / p` coincides with the
   `(r + 1)`-th base-`p` digit `(n / p ^ (r + 1)) % p` of `n` and forces an explicit Kummer carry
   `p ^ (r + 2) ≤ 2 * (n % p ^ (r + 2))`.
2. Isolating `H1` (exact absorption of `Nat.sqrt (M * T) + 1` into `T / B` once `9 * B ^ 2 * M ≤ T`)
   and `H2` (exact absorption of the `+ 1` boundary digit-sieve sum into `T / B` when `B * Y * Z ≤ T`
   and `p ^ (R p + 1) ≤ Z`, plus `(2 / 3) ^ R p` contraction of the main digit-sieve sum).
3. Leaving `H3`: the compressed main-term `(2 / 3) ^ R p` digit-sieve + quotient-digit core.
-/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1

open Finset
open scoped BigOperators

/-- Square-sieve loss absorption: once `9 * B ^ 2 * M ≤ T` (`2 ≤ B`, `1 ≤ M`),
`T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B)`. -/
def H1 : Prop :=
  ∀ B M T : ℕ, 2 ≤ B → 1 ≤ M → 9 * B ^ 2 * M ≤ T →
    T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B)

/-- Digit-sieve boundary sum absorption (`≤ T / B` when `B * Y * Z ≤ T` and `p ^ (R p + 1) ≤ Z`)
and odd-prime `(2 / 3) ^ R p` exponential contraction of the main digit-sieve term. -/
def H2 : Prop :=
  ∀ B T Y Z : ℕ, ∀ R : ℕ → ℕ,
    2 ≤ B → B * Y * Z ≤ T →
    (∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime, p ^ (R p + 1) ≤ Z) →
    ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p ≤
      T / B + ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (2 ^ R p * (T / p)) / 3 ^ R p

/-- Compressed `(2 / 3) ^ R p` digit-sieve and quotient base-`p` upper-digit core. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    ∃ T Y Z : ℕ, ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      B ≤ Y ∧
      9 * B ^ 2 * B.factorial ^ ((k + 1) ^ 2) ≤ T ∧
      B * Y * Z ≤ T ∧
      (∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime, p ^ (R p + 1) ≤ Z) ∧
      3 * (k + 1) * (T / B) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (2 ^ R p * (T / p)) / 3 ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
        let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
        ∀ i ≤ k,
          (2 * n < p ^ 2 → ¬ p ∣ n - i) ∧
          (p ^ 2 ≤ 2 * n → p ∣ n - i →
            ∃ r : ℕ, p < 2 * ((((n - i) / p) / p ^ r) % p))

/-- When `i ≤ n`, `i < p`, and `p ∣ n - i`, shifting `n` by `i` identifies `((n - i) / p) / p ^ r`
with `n / p ^ (r + 1)`. -/
theorem quotient_digit_eq {n i p : ℕ} (hp : p.Prime) (hi_lt_p : i < p) (hi_le_n : i ≤ n)
    (hdvd : p ∣ n - i) (r : ℕ) :
    ((n - i) / p) / p ^ r = n / p ^ (r + 1) := by
  obtain ⟨q, hq⟩ := hdvd
  have hn_eq : n = i + q * p := by rw [mul_comm]; omega
  have hdiv1 : n / p = (n - i) / p := by
    rw [hq, Nat.mul_div_right q hp.pos, hn_eq, Nat.add_mul_div_right i q hp.pos,
      Nat.div_eq_zero_iff.mpr (Or.inr hi_lt_p), zero_add]
  rw [← hdiv1, Nat.div_div_eq_div_mul, mul_comm, ← Nat.pow_succ]

/-- An upper-half `m`-th base-`p` digit `p < 2 * ((n / p ^ m) % p)` forces a Kummer carry
`p ^ (m + 1) ≤ 2 * (n % p ^ (m + 1))`. -/
theorem carry_of_upper_base_digit {n p m : ℕ} (hp3 : 3 ≤ p)
    (hupper : p < 2 * ((n / p ^ m) % p)) :
    p ^ (m + 1) ≤ 2 * (n % p ^ (m + 1)) := by
  let P := p ^ m
  have hP_pos : 0 < P := Nat.pos_of_ne_zero (pow_ne_zero m (by omega))
  have hPp_pos : 0 < P * p := Nat.mul_pos hP_pos (by omega)
  let rem := n % (P * p)
  let quo := n / (P * p)
  have hn_decomp : n = rem + (p * quo) * P := by
    have hdm := (Nat.div_add_mod n (P * p)).symm
    change n = P * p * quo + rem at hdm
    linarith
  have hrem_lt : rem < P * p := Nat.mod_lt n hPp_pos
  have hdiv_P : n / P = rem / P + p * quo := by
    conv_lhs => rw [hn_decomp]
    exact Nat.add_mul_div_right rem (p * quo) hP_pos
  have hrem_div_lt : rem / P < p :=
    (Nat.div_lt_iff_lt_mul hP_pos).mpr (by linarith)
  have hdigit : (n / P) % p = rem / P := by
    rw [hdiv_P, mul_comm p quo, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_div_lt]
  change p < 2 * ((n / P) % p) at hupper
  rw [hdigit] at hupper
  have hmul_le : P * (rem / P) ≤ rem := Nat.mul_div_le rem P
  change P * p ≤ 2 * rem
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R5_H3_R1.H3 := by
  intro h1 h2 h3 k
  obtain ⟨B, hB2, hkB, T, Y, Z, R, G, hGT, hBY, h9BM, hBYZ, hRZ, hGcard, hG⟩ := h3 k
  let M := B.factorial ^ ((k + 1) ^ 2)
  have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (Nat.factorial_pos B)
  have hsq_loss : T / B + Nat.sqrt (M * T) + 1 ≤ 2 * (T / B) :=
    h1 B M T hB2 hM_pos h9BM
  have hdig_loss := h2 B T Y Z R hB2 hBYZ hRZ
  have htotal_lt : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
      (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card := by
    have h1' := Nat.mul_le_mul_left (k + 1) hsq_loss
    have h2' := Nat.mul_le_mul_left (k + 1) hdig_loss
    nlinarith
  refine ⟨B, hB2, hkB, T, Y, R, G, hGT, htotal_lt, fun t ht p hp hYp => ?_⟩
  dsimp only
  set n := M * (t + 1) - 1
  intro i hik
  obtain ⟨hno_large, hmed⟩ := hG t ht p hp hYp i hik
  refine ⟨hno_large, fun hle hdvd => ?_⟩
  have hBfac : B ≤ B.factorial := Nat.self_le_factorial B
  have hBM : B ≤ M := by
    calc
      B ≤ B.factorial := hBfac
      _ = B.factorial ^ 1 := (pow_one _).symm
      _ ≤ B.factorial ^ ((k + 1) ^ 2) :=
          Nat.pow_le_pow_right (Nat.factorial_pos B) (by nlinarith)
  have hMt : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  have hi_le_n : i ≤ n := by change i ≤ M * (t + 1) - 1; omega
  have hi_lt_p : i < p := by omega
  have hp3 : 3 ≤ p := by omega
  obtain ⟨r, hr_upper⟩ := hmed hle hdvd
  rw [quotient_digit_eq hp hi_lt_p hi_le_n hdvd r] at hr_upper
  exact ⟨r + 2, by omega, carry_of_upper_base_digit hp3 hr_upper⟩

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R1
