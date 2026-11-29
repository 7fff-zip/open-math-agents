import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1
import Mathlib

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1

open Finset

/-- A trailing block of maximal digits bounds the valuation of every shift shorter than the block's modulus. -/
def H1 : Prop :=
  ∀ n p L i : ℕ, p.Prime → i < n → i + 1 < p ^ L → p ^ L ∣ n + 1 →
    padicValNat p (n - i) ≤
      ((Ico 1 (Nat.log p n + 2)).filter
        (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p))).card

/-- The analytic existence question after imposing a modulus for all primes up to twice the window size. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    Nat.factorial (2 * k) ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      let v := padicValNat p (n - i)
      let cofactor := (n - i) / p ^ v
      v ≤ ((Ico 1 (Nat.log p cofactor + 2)).filter
        (fun j => p ≤ 2 * ((cofactor / p ^ (j - 1)) % p))).card

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1.H2 := by
  intro hprefix hexists k hk
  obtain ⟨n, hkn, hprogression, hlarge⟩ := hexists k hk
  have hsmall_dvd : Nat.factorial (k + 1) ^ (k + 1) ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (Nat.factorial_dvd_factorial (by omega : k + 1 ≤ 2 * k)) _).trans
      hprogression
  obtain ⟨t, ht⟩ := hsmall_dvd
  refine ⟨t, n, ht.trans (Nat.mul_comm _ _), hkn, ?_, hlarge⟩
  intro p hp hkp hp2k i hik _
  have hi : i + 1 < p ^ 2 := by nlinarith [hp.two_le]
  have hpow : p ^ 2 ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hp2k) 2).trans
      ((pow_dvd_pow _ (by omega : 2 ≤ k + 1)).trans hprogression)
  exact hprefix n p 2 i hp (hik.trans_lt hkn) hi hpow

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1
