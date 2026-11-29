import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
# Valuations through the factorization (`R3.H2.R1.H2.R3.H3.R1.H2.R1.H2.R2`)

The step bounds sums of `p`-adic valuations `padicValNat p (n - i)` of the factors `n - i`.

`H1` identifies the `p`-adic valuation with the exponent of `p` in the factorization:
`padicValNat p m = m.factorization p` for prime `p`.

`H2` is the step with each `padicValNat p (n - i)` written as `(n - i).factorization p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R2

open Finset

/-- The `p`-adic valuation is the exponent of `p` in the factorization. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → padicValNat p m = m.factorization p

/-- The step with the valuations written through `factorization`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B n : ℕ, k < n ∧ ∃ L : ℕ → ℕ,
    (∀ p : ℕ, p.Prime → p ≤ B →
      p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (k + 1), (n - i).factorization p ≤ L p) ∧
    (∀ p : ℕ, p.Prime → B < p → p ≤ n →
      ∑ i ∈ range (k + 1), (n - i).factorization p ≤
        ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1.H2 := by
  intro h1 h2 K
  have e : ∀ p : ℕ, p.Prime → ∀ n i : ℕ, padicValNat p (n - i) = (n - i).factorization p :=
    fun p hp n i => h1 p (n - i) hp
  have es : ∀ p : ℕ, p.Prime → ∀ n k : ℕ, ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) =
      ∑ i ∈ Finset.range (k + 1), (n - i).factorization p :=
    fun p hp n k => Finset.sum_congr rfl (fun i _ => h1 p (n - i) hp)
  obtain ⟨k, hK, B, n, hn, L, ha, hb⟩ := h2 K
  refine ⟨k, hK, B, n, hn, L, fun p hp hpB => ?_, fun p hp hpB hpn => ?_⟩
  · rw [es p hp]; exact ha p hp hpB
  · rw [es p hp]; exact hb p hp hpB hpn

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R2
