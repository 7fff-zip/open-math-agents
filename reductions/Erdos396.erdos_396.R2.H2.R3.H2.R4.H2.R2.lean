import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R2 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2
-- Credit: @Narden91

/-!
# Quadratic-smoothness sieve, dyadic-square elimination, and sub-square carry survival for Erdos 396

Reduces `OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H2` (existence of enough progression indices
`t < T` along `n = M * (t + 1) - 1` where every prime `p > B` dividing some `n - i` (`i ≤ k`)
exhibits a higher-scale Legendre quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j` for some
`j ≥ 2`) to two canonical analytic-sieve milestones on the `√(2n)`-smooth tuple set `G₀`
(100% orthogonal to `R1`, which merely rewrites the jump as a remainder inequality):

1. `H1` (Uniform linear-density `√(2n)`-smooth tuple sieve): for every `k` and multiplier
   `c ≥ 1`, there exists `B₁ ≥ 2 * k + 2` such that for all `B ≥ B₁` and every `B`-smooth
   modulus `M > k + 1`, eventually for all large `T` the canonical `√(2n)`-smooth tuple set
     `G₀ = {t < T | ∀ p > B prime, ∀ i ≤ k, p ∣ M*(t+1)-1-i → p^2 ≤ 2*(M*(t+1)-1)}`
   has cardinality strictly exceeding `c * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
2. `H2` (Positive sub-square carry-survival ratio inside `G₀`): for every `k`, there exist
   `c ≥ 1` and `B₂ ≥ 2 * k + 2` such that for all `B ≥ B₂` and every `B`-smooth `M > k + 1`,
   eventually for all large `T`, at least a `1 / c` fraction of indices `t ∈ G₀` satisfy the
   higher-scale (`j ≥ 2`) base-`p` carry condition `p ^ j ≤ 2 * (n % p ^ j)` at every
   sub-square prime `p > B` with `p ^ 2 ≤ n` dividing some `n - i` (`i ≤ k`).

Inside `section Helpers` and `main`, we prove unconditionally:
- Exact base-`p` carry characterization `2 * (n / q) < (2 * n) / q ↔ q ≤ 2 * (n % q)`.
- Automatic `j = 2` Legendre jump on the top dyadic range `n < p ^ 2 ≤ 2 * n`, eliminating
  all primes in `(√n, √(2n)]` from the carry sieve.
- Exact jump-to-quadratic-smoothness implication (`2 * (n / p ^ j) < (2 * n) / p ^ j` with
  `j ≥ 2` forces `p ^ 2 ≤ 2 * n`) and exact Finset identity `G_carry = G_jump`.
- Cutoff synchronization `B = max B₁ B₂`, `T = max T₁ T₂`, and cancellation of `c ≥ 1`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2

open Finset
open scoped Classical

/-- Uniform linear-density lower bound for `√(2n)`-smooth `(k + 1)`-tuples along `B`-smooth
progressions `n = M * (t + 1) - 1`. -/
def H1 : Prop :=
  ∀ k c : ℕ, 1 ≤ c → ∃ B₁ : ℕ, 2 * k + 2 ≤ B₁ ∧
    ∀ B : ℕ, B₁ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₁ : ℕ, ∀ T : ℕ, T₁ ≤ T →
        c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) <
          ((range T).filter fun t =>
            ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
              p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card

/-- Positive sub-square (`p ^ 2 ≤ n`) higher-scale base-`p` carry survival ratio inside the
canonical `√(2n)`-smooth tuple set along `B`-smooth progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ c B₂ : ℕ, 1 ≤ c ∧ 2 * k + 2 ≤ B₂ ∧
    ∀ B : ℕ, B₂ ≤ B → ∀ M : ℕ, k + 1 < M →
      (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ T₂ : ℕ, ∀ T : ℕ, T₂ ≤ T →
        ((range T).filter fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)).card ≤
        c * ((range T).filter fun t =>
          (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
          (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
            p ∣ M * (t + 1) - 1 - i →
              ∃ j : ℕ, 2 ≤ j ∧
                p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))).card

section Helpers

private lemma legendre_jump_iff_mod {n q : ℕ} (hq : 0 < q) :
    2 * (n / q) < (2 * n) / q ↔ q ≤ 2 * (n % q) := by
  have h2n : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (q * (n / q) + n % q) := by rw [Nat.div_add_mod]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by ring
  have hquot : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [h2n, Nat.mul_add_div hq]
  rw [hquot]
  constructor
  · intro hlt
    by_contra hlt'
    have h0 : (2 * (n % q)) / q = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt')
    omega
  · intro hge
    have hpos : 0 < (2 * (n % q)) / q := Nat.div_pos hge hq
    omega

private lemma legendre_jump_of_dyadic_sq {n p : ℕ} (hp : 0 < p)
    (h1 : n < p ^ 2) (h2 : p ^ 2 ≤ 2 * n) :
    2 * (n / p ^ 2) < (2 * n) / p ^ 2 := by
  have hq : 0 < p ^ 2 := pow_pos hp 2
  rw [legendre_jump_iff_mod hq, Nat.mod_eq_of_lt h1]
  exact h2

private lemma sq_le_two_mul_of_legendre_jump {n p j : ℕ} (hp : 0 < p) (hj : 2 ≤ j)
    (hjump : 2 * (n / p ^ j) < (2 * n) / p ^ j) :
    p ^ 2 ≤ 2 * n := by
  have hle : p ^ j ≤ 2 * n := by
    by_contra hlt
    have h0 : (2 * n) / p ^ j = 0 := Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt)
    omega
  exact (Nat.pow_le_pow_right hp hj).trans hle

private lemma carry_smooth_eq_jump {k B M T : ℕ} :
    ((range T).filter fun t =>
      (∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
      (∀ p : ℕ, p.Prime → B < p → p ^ 2 ≤ M * (t + 1) - 1 → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j))) =
    ((range T).filter fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j) := by
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨htT, hsm, hcar⟩
    refine ⟨htT, fun p hp hBp i hik hdvd => ?_⟩
    have h2n : p ^ 2 ≤ 2 * (M * (t + 1) - 1) := hsm p hp hBp i hik hdvd
    by_cases hsub : p ^ 2 ≤ M * (t + 1) - 1
    · obtain ⟨j, hj2, hmod⟩ := hcar p hp hBp hsub i hik hdvd
      exact ⟨j, hj2, (legendre_jump_iff_mod (pow_pos hp.pos j)).mpr hmod⟩
    · exact ⟨2, le_rfl, legendre_jump_of_dyadic_sq hp.pos (Nat.lt_of_not_ge hsub) h2n⟩
  · rintro ⟨htT, hjump⟩
    refine ⟨htT, fun p hp hBp i hik hdvd => ?_, fun p hp hBp _ i hik hdvd => ?_⟩
    · obtain ⟨j, hj2, hj⟩ := hjump p hp hBp i hik hdvd
      exact sq_le_two_mul_of_legendre_jump hp.pos hj2 hj
    · obtain ⟨j, hj2, hj⟩ := hjump p hp hBp i hik hdvd
      exact ⟨j, hj2, (legendre_jump_iff_mod (pow_pos hp.pos j)).mp hj⟩

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H2 := by
  intro hsmooth hsurv k
  obtain ⟨c, B₂, hc1, hB₂, hsurv_k⟩ := hsurv k
  obtain ⟨B₁, hB₁, hsmooth_k⟩ := hsmooth k c hc1
  let B : ℕ := max B₁ B₂
  have hBk : 2 * k + 2 ≤ B := hB₁.trans (le_max_left B₁ B₂)
  refine ⟨B, hBk, fun M hkM hMsmooth => ?_⟩
  obtain ⟨T₁, hT₁⟩ := hsmooth_k B (le_max_left B₁ B₂) M hkM hMsmooth
  obtain ⟨T₂, hT₂⟩ := hsurv_k B (le_max_right B₁ B₂) M hkM hMsmooth
  let T : ℕ := max T₁ T₂
  let G : Finset ℕ := (range T).filter fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
      p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 2 ≤ j ∧
          2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j
  have h1 := hT₁ T (le_max_left T₁ T₂)
  have h2 := hT₂ T (le_max_right T₁ T₂)
  rw [carry_smooth_eq_jump] at h2
  have hlt : c * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < c * G.card :=
    lt_of_lt_of_le h1 h2
  have hcard : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card :=
    Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨T, G, Finset.filter_subset _ _, hcard, fun t ht => (Finset.mem_filter.mp ht).2⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R2
