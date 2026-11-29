import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2
import Mathlib

/-!
# Valuations through the factorization (`R1.H2.R3.H2.R2.H2.R2.H3.R2.H4.R1`)

The step (under its premises) bounds the `p`-adic valuations of the factors `n - i` of the falling factorial by counts of base-`p` carry positions.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the factorization:
`padicValNat p m = m.factorization p` for prime `p`.

`H2` is the step with each `padicValNat p (n - i)` written as `(n - i).factorization p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2_H4_R1

open Finset
open scoped BigOperators

/-- The `p`-adic valuation is the exponent of `p` in the factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the valuations written through `factorization`. -/
def H2 : Prop :=
  (∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1) →
  (∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ^ j ≤ 2 * n) →
  (∀ n p L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 → ∀ j ∈ Finset.Icc 1 L, p ^ j ≤ 2 * (n % p ^ j)) →
  ((∀ p n L : ℕ, p.Prime → 0 < n → p ^ L ∣ n + 1 →
 L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
 (∀ p n : ℕ, p.Prime →
 ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) ≤
 ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) →
 ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
 (∀ p : ℕ, p.Prime → p ≤ k → ∑ i ∈ Finset.range (k + 1), (n - i).factorization p ≤
 ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
 (∀ p : ℕ, p.Prime → k < p → p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ n - i →
 (n - i).factorization p ≤
 ((Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card) ∧
 (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
 (n - i).factorization p ≤
 ((Finset.Ico 1 (2 * ((n - i) / p ^ (n - i).factorization p) + 1)).filter
 fun j => p ^ j ≤ 2 * (((n - i) / p ^ (n - i).factorization p) % p ^ j)).card))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2.H4 := by
  intro h1 h2 q1 q2 q3 q4 q5 k hk
  have e : ∀ p : ℕ, p.Prime → ∀ n i : ℕ, padicValNat p (n - i) = (n - i).factorization p :=
    fun p hp n i => h1 p (n - i) hp
  have es : ∀ p : ℕ, p.Prime → ∀ n k : ℕ, ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p :=
    fun p hp n k => Finset.sum_congr rfl (fun i _ => h1 p (n - i) hp)
  obtain ⟨n, hn, ha, hb, hc⟩ := h2 q1 q2 q3 q4 q5 k hk
  exact ⟨n, hn, fun p hp hpk => by rw [es p hp]; exact ha p hp hpk,
    fun p hp hkp hp2 i hi hd => by rw [e p hp]; exact hb p hp hkp hp2 i hi hd,
    fun p hp hkp i hi hd => by rw [e p hp]; exact hc p hp hkp i hi hd⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R2_H3_R2_H4_R1
