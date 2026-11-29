import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2

/-!
# Orthogonal Seed-Class Reduction, Exact 3-Adic Ledger, and Fermat Prime Classification for R2.H2

This reduction is orthogonal to the merged small-supplier split `R1` (which splits by membership of
`11, 13, 19` without reducing the exponent seed classes). Here we factor out the shared `3 ^ 7`
unitary reconstruction, exact 3-adic valuation balance, seed-class trichotomy, forced-prime
stripping, and kernel-certified Fermat prime classification `< 2 ^ 34` once across the entire
problem:

1. Unitary reconstruction and exact 3-adic ledger:
   Reconstruct `P = {5, 7, 23, 137, 547, r, s} ∪ Q` satisfying
   `(2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p`,
   invoke the merged `facts` (closure, seed membership, unique supplier, seed closure), and prove
   the exact stripped 3-adic valuation identity
   `(2 ^ a + 1).factorization 3 + (r + 1).factorization 3 + (s + 1).factorization 3 + ∑ p ∈ Q, (p + 1).factorization 3 = 4`.
2. Unconditional elimination of `a % 4 = 2` (contradicts `¬ 5 ∣ 2 ^ a + 1`), splitting `a` into
   four remaining seed classes:
   - `H1` (`a % 2 = 1`): proves `3 ∣ 2 ^ a + 1`, drops the 3-adic ledger `4 → 3`, proves
     `(a.primeFactors.filter (· ≤ 257)).card ≤ 1`, rules out `27 ∣ a` and `p ^ 2 ∣ a` for
     `p ∈ {5, 7, 11, 13}`, and forces `r = 19` whenever `9 ∣ a ∨ 11 ∣ a ∨ 13 ∣ a` (via `19`,
     `683`, and `2731` prime chains).
   - `H2` (`a % 8 = 4`): forces closed `17 ∈ Q`, strips `17` to the exact equation
     `(2 ^ a + 1) * 8192 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q', (p + 1) = 2 ^ (a + 1) * 153 * r * s * ∏ p ∈ Q', p`,
     drops the exact 3-adic ledger `4 → 2`, proves `17` is closed against `Q' ∪ {r, s}`, and rules
     out every odd divisor `k ∈ [3, 63]` of `a`.
   - `H3` (`a % 16 = 8`): forces and strips closed `{11, 43, 257} ⊆ Q` to the exact equation
     `(2 ^ a + 1) * 131072 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q', (p + 1) = 2 ^ (a + 1) * 2313 * r * s * ∏ p ∈ Q', p`,
     drops the exact 3-adic ledger `4 → 2`, proves all three of `{11, 43, 257}` are closed against
     `Q' ∪ {r, s}`, and rules out every odd divisor `k ∈ [3, 31]` of `a`.
   - `H4` (`1048576 ∣ a`): proves existence of a Fermat seed divisor `q ∣ Nat.fermatNumber t`
     (`t ≥ 20`, `q % 3 = 2`), classifies all candidates `< 2 ^ 34` via kernel-verified squaring
     (adapted from the merged `X1Endpoint` classification by `@futurum-dev` in `R2.H2.R1.H2`),
     and eliminates `q = 167772161` unconditionally via `167772161 → 27962027 → 7541 → 419`
     (`5 ∣ 420 ∧ 7 ∣ 420`, contradicting the disjoint-supplier hypotheses without assuming `13` or
     `19` in `P`), yielding an explicit closed Fermat seed prime `q ∈ insert r (insert s Q)` with
     `2 ^ 34 ≤ q`, `q % 3 = 2`, `2 ^ 22 ∣ q - 1`, and remaining 3-adic sum `≤ 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)

/-- Odd-exponent branch (`a % 2 = 1`), carrying the dropped 3-adic budget (`≤ 3`), exact 3-adic
balance (`= 4`), unique small-prime divisibility up to 257, no squares of `{5, 7, 11, 13}` or `27`,
and forced `r = 19` whenever `9 ∣ a ∨ 11 ∣ a ∨ 13 ∣ a`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → a % 2 = 1 → ¬ 5 ∣ 2 ^ a + 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d) →
    (a.primeFactors.filter (fun p => p % 3 = 2)).card ≤ 4 →
    3 ∣ 2 ^ a + 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → Odd d → d ≠ 11 → d ≠ 13 → ¬ d ∣ a) →
    (a.primeFactors.filter (· ≤ 257)).card ≤ 1 →
    ¬ 27 ∣ a →
    (∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), ¬ p ^ 2 ∣ a) →
    ∀ r s : ℕ, r.Prime → s.Prime → r ≠ s →
      r ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) → s ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) →
      5 ∣ r + 1 → ¬ 7 ∣ r + 1 → 7 ∣ s + 1 → ¬ 5 ∣ s + 1 →
      ((9 ∣ a ∨ 11 ∣ a ∨ 13 ∣ a) → r = 19) →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
        (2 ^ a + 1).factorization 3 + (r + 1).factorization 3 + (s + 1).factorization 3 +
          ∑ p ∈ Q, (p + 1).factorization 3 = 4 →
        (r + 1).factorization 3 + (s + 1).factorization 3 + ∑ p ∈ Q, (p + 1).factorization 3 ≤ 3 →
        (2 ^ a + 1) * 4096 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q, (p + 1) =
          2 ^ (a + 1) * 81 * r * s * ∏ p ∈ Q, p → a ≤ A

/-- Mod-8 = 4 branch (`17 ∣ 2 ^ a + 1`), with closed `17` stripped out of `Q`, exact balance
`8192 / 153`, exact dropped 3-adic ledger `= 2`, closure of `17`, and no odd divisor `k ∈ [3, 63]`
of `a`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → a % 8 = 4 → ¬ 5 ∣ 2 ^ a + 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d) →
    (∀ k, 3 ≤ k → k ≤ 63 → Odd k → ¬ k ∣ a) →
    ∀ r s : ℕ, r.Prime → s.Prime → r ≠ s →
      r ∉ ({2, 3, 5, 7, 17, 23, 137, 547} : Finset ℕ) →
      s ∉ ({2, 3, 5, 7, 17, 23, 137, 547} : Finset ℕ) →
      5 ∣ r + 1 → ¬ 7 ∣ r + 1 → ¬ 17 ∣ r + 1 →
      7 ∣ s + 1 → ¬ 5 ∣ s + 1 → ¬ 17 ∣ s + 1 →
      ∀ Q' : Finset ℕ, (∀ p ∈ Q', p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2, 3, 5, 7, 17, 23, 137, 547} : Finset ℕ) ∧
        ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 17 ∣ p + 1) →
        (r + 1).factorization 3 + (s + 1).factorization 3 + ∑ p ∈ Q', (p + 1).factorization 3 = 2 →
        (2 ^ a + 1) * 8192 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q', (p + 1) =
          2 ^ (a + 1) * 153 * r * s * ∏ p ∈ Q', p → a ≤ A

/-- Mod-16 = 8 branch (`257 ∣ 2 ^ a + 1`), with closed `{11, 43, 257}` stripped out of `Q`, exact
balance `131072 / 2313`, exact dropped 3-adic ledger `= 2`, closure of all three of `{11, 43, 257}`,
and no odd divisor `k ∈ [3, 31]` of `a`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → a % 16 = 8 → ¬ 5 ∣ 2 ^ a + 1 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d) →
    (∀ k, 3 ≤ k → k ≤ 31 → Odd k → ¬ k ∣ a) →
    ∀ r s : ℕ, r.Prime → s.Prime → r ≠ s →
      r ∉ ({2, 3, 5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) →
      s ∉ ({2, 3, 5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) →
      5 ∣ r + 1 → ¬ 7 ∣ r + 1 → 7 ∣ s + 1 → ¬ 5 ∣ s + 1 →
      (∀ x ∈ ({11, 43, 257} : Finset ℕ), ¬ x ∣ r + 1 ∧ ¬ x ∣ s + 1) →
      ∀ Q' : Finset ℕ, (∀ p ∈ Q', p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2, 3, 5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) ∧
        ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 11 ∣ p + 1 ∧ ¬ 43 ∣ p + 1 ∧ ¬ 257 ∣ p + 1) →
        (r + 1).factorization 3 + (s + 1).factorization 3 + ∑ p ∈ Q', (p + 1).factorization 3 = 2 →
        (2 ^ a + 1) * 131072 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q', (p + 1) =
          2 ^ (a + 1) * 2313 * r * s * ∏ p ∈ Q', p → a ≤ A

/-- High 2-adic seed branch (`1048576 ∣ a`), carrying an explicit closed Fermat seed prime
`q ∈ insert r (insert s Q)` with `2 ^ 34 ≤ q`, `q % 3 = 2`, `2 ^ 22 ∣ q - 1`, `q ∣ 2 ^ a + 1`,
and dropped 3-adic sum `≤ 3` on `(insert r (insert s Q)).erase q`. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → 1048576 ∣ a → ¬ 5 ∣ 2 ^ a + 1 →
    ∀ r s : ℕ, r.Prime → s.Prime → r ≠ s →
      r ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) → s ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) →
      5 ∣ r + 1 → ¬ 7 ∣ r + 1 → 7 ∣ s + 1 → ¬ 5 ∣ s + 1 →
      ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1) →
        (r + 1).factorization 3 + (s + 1).factorization 3 + ∑ p ∈ Q, (p + 1).factorization 3 = 4 →
        (∃ q ∈ insert r (insert s Q), 2 ^ 34 ≤ q ∧ q % 3 = 2 ∧ 2 ^ 22 ∣ q - 1 ∧
          q ∣ 2 ^ a + 1 ∧ (∀ p ∈ insert r (insert s Q), ¬ q ∣ p + 1) ∧
          ∑ p ∈ (insert r (insert s Q)).erase q, (p + 1).factorization 3 ≤ 3) →
        (2 ^ a + 1) * 4096 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q, (p + 1) =
          2 ^ (a + 1) * 81 * r * s * ∏ p ∈ Q, p → a ≤ A

/- ### Unitary reconstruction and exact 3-adic valuation balance -/

theorem reconstruct_full {a r s : ℕ} {Q : Finset ℕ}
    (hr : r.Prime) (hs : s.Prime) (hrs : r ≠ s)
    (hrx : r ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ))
    (hsx : s ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ))
    (hr5 : 5 ∣ r + 1) (hs7 : 7 ∣ s + 1)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ r ∧ p ≠ s ∧
      p ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1)
    (E : (2 ^ a + 1) * 4096 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * 81 * r * s * ∏ p ∈ Q, p) :
    let P : Finset ℕ := ({5, 7, 23, 137, 547} : Finset ℕ) ∪ insert r (insert s Q)
    (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3) ∧
    (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p := by
  intro P
  let B : Finset ℕ := {5, 7, 23, 137, 547}
  let R : Finset ℕ := insert r (insert s Q)
  have hdisj_BR : Disjoint B R := disjoint_left.mpr fun p hpB hpR => by
    simp only [R, mem_insert] at hpR
    have hpBad : p ∈ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) := by
      simp only [B, mem_insert, mem_singleton] at hpB ⊢
      rcases hpB with rfl | rfl | rfl | rfl | rfl <;> decide
    rcases hpR with rfl | rfl | hpQ
    · exact hrx hpBad
    · exact hsx hpBad
    · exact (hQ p hpQ).2.2.2.1 hpBad
  have hr_not_sQ : r ∉ insert s Q := by
    simp only [mem_insert, not_or]
    exact ⟨hrs, fun hrQ => (hQ r hrQ).2.1 rfl⟩
  have hs_not_Q : s ∉ Q := fun hsQ => (hQ s hsQ).2.2.1 rfl
  have hP_prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hp
    rcases mem_union.mp hp with hpB | hpR
    · simp only [mem_insert, mem_singleton] at hpB
      rcases hpB with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · simp only [mem_insert] at hpR
      rcases hpR with rfl | rfl | hpQ
      · refine ⟨hr, ?_, ?_⟩
        · intro h; rw [h] at hrx; exact hrx (by decide)
        · intro h; rw [h] at hrx; exact hrx (by decide)
      · refine ⟨hs, ?_, ?_⟩
        · intro h; rw [h] at hsx; exact hsx (by decide)
        · intro h; rw [h] at hsx; exact hsx (by decide)
      · refine ⟨(hQ p hpQ).1, ?_, ?_⟩
        · intro h; have hx := (hQ p hpQ).2.2.2.1; rw [h] at hx; exact hx (by decide)
        · intro h; have hx := (hQ p hpQ).2.2.2.1; rw [h] at hx; exact hx (by decide)
  have hB1 : (∏ p ∈ B, (p + 1)) = 87118848 := by decide
  have hB0 : (∏ p ∈ B, p) = 60325895 := by decide
  have hP1 : (∏ p ∈ P, (p + 1)) = 87118848 * ((r + 1) * ((s + 1) * ∏ p ∈ Q, (p + 1))) := by
    change ∏ p ∈ B ∪ R, (p + 1) = _
    rw [prod_union hdisj_BR, hB1, prod_insert hr_not_sQ, prod_insert hs_not_Q]
  have hP0 : (∏ p ∈ P, p) = 60325895 * (r * (s * ∏ p ∈ Q, p)) := by
    change ∏ p ∈ B ∪ R, p = _
    rw [prod_union hdisj_BR, hB0, prod_insert hr_not_sQ, prod_insert hs_not_Q]
  have hr_eq : 5 * ((r + 1) / 5) = r + 1 := Nat.mul_div_cancel' hr5
  have hs_eq : 7 * ((s + 1) / 7) = s + 1 := Nat.mul_div_cancel' hs7
  refine ⟨hP_prime, ?_⟩
  rw [hP1, hP0, ← hr_eq, ← hs_eq]
  nlinarith only [E]

theorem exact_three_ledger {a r s : ℕ} {Q : Finset ℕ}
    (hr : r.Prime) (hs : s.Prime)
    (hrx : r ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ))
    (hsx : s ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ))
    (hr5 : 5 ∣ r + 1) (hs7 : 7 ∣ s + 1)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ r ∧ p ≠ s ∧
      p ∉ ({2, 3, 5, 7, 23, 137, 547} : Finset ℕ) ∧ ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1)
    (E : (2 ^ a + 1) * 4096 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q, (p + 1) =
      2 ^ (a + 1) * 81 * r * s * ∏ p ∈ Q, p) :
    (2 ^ a + 1).factorization 3 + (r + 1).factorization 3 + (s + 1).factorization 3 +
      ∑ p ∈ Q, (p + 1).factorization 3 = 4 := by
  have hr3 : r ≠ 3 := fun h => by rw [h] at hrx; exact hrx (by decide)
  have hs3 : s ≠ 3 := fun h => by rw [h] at hsx; exact hsx (by decide)
  have hQ3 : ∀ p ∈ Q, p ≠ 3 := fun p hp h => by have hx := (hQ p hp).2.2.2.1; rw [h] at hx; exact hx (by decide)
  have hr5_pos : (r + 1) / 5 ≠ 0 := by
    have := Nat.le_of_dvd (Nat.succ_pos r) hr5
    exact (Nat.div_pos this (by decide)).ne'
  have hs7_pos : (s + 1) / 7 ≠ 0 := by
    have := Nat.le_of_dvd (Nat.succ_pos s) hs7
    exact (Nat.div_pos this (by decide)).ne'
  have hQ1_ne0 : (∏ p ∈ Q, (p + 1)) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have hQ0_ne0 : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr fun p hp => (hQ p hp).1.ne_zero
  have hval := congrArg (fun n => n.factorization 3) E
  have hv_div5 : ((r + 1) / 5).factorization 3 = (r + 1).factorization 3 := by
    have hmul : 5 * ((r + 1) / 5) = r + 1 := Nat.mul_div_cancel' hr5
    have h53 : ¬ 3 ∣ 5 := by decide
    have h := congrArg (fun n => n.factorization 3) hmul
    rw [Nat.factorization_mul (by decide) hr5_pos, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h53, zero_add] at h
    exact h
  have hv_div7 : ((s + 1) / 7).factorization 3 = (s + 1).factorization 3 := by
    have hmul : 7 * ((s + 1) / 7) = s + 1 := Nat.mul_div_cancel' hs7
    have h73 : ¬ 3 ∣ 7 := by decide
    have h := congrArg (fun n => n.factorization 3) hmul
    rw [Nat.factorization_mul (by decide) hs7_pos, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd h73, zero_add] at h
    exact h
  have hv_4096 : (4096 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hv_2pow : (2 ^ (a + 1)).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hv_81 : (81 : ℕ).factorization 3 = 4 := by
    change (3 ^ 4).factorization 3 = 4
    rw [Nat.factorization_pow_self Nat.prime_three]
  have hv_r : r.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h).symm
  have hv_s : s.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun h =>
      hs3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp h).symm
  have hv_Q0 : (∏ p ∈ Q, p).factorization 3 = 0 := by
    rw [Nat.factorization_prod (fun p hp => (hQ p hp).1.ne_zero), Finsupp.finsetSum_apply]
    refine sum_eq_zero fun p hp => ?_
    exact Nat.factorization_eq_zero_of_not_dvd fun h =>
      hQ3 p hp ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ p hp).1).mp h).symm
  have hL1 : (2 ^ a + 1) * 4096 ≠ 0 := mul_ne_zero (Nat.succ_ne_zero _) (by decide)
  have hL2 : (2 ^ a + 1) * 4096 * ((r + 1) / 5) ≠ 0 := mul_ne_zero hL1 hr5_pos
  have hL3 : (2 ^ a + 1) * 4096 * ((r + 1) / 5) * ((s + 1) / 7) ≠ 0 := mul_ne_zero hL2 hs7_pos
  have hR1 : 2 ^ (a + 1) * 81 ≠ 0 := mul_ne_zero (Nat.two_pow_pos _).ne' (by decide)
  have hR2 : 2 ^ (a + 1) * 81 * r ≠ 0 := mul_ne_zero hR1 hr.ne_zero
  have hR3 : 2 ^ (a + 1) * 81 * r * s ≠ 0 := mul_ne_zero hR2 hs.ne_zero
  rw [Nat.factorization_mul hL3 hQ1_ne0, Nat.factorization_mul hL2 hs7_pos,
    Nat.factorization_mul hL1 hr5_pos, Nat.factorization_mul (Nat.succ_ne_zero _) (by decide),
    Nat.factorization_mul hR3 hQ0_ne0, Nat.factorization_mul hR2 hs.ne_zero,
    Nat.factorization_mul hR1 hr.ne_zero, Nat.factorization_mul (Nat.two_pow_pos _).ne' (by decide),
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    hv_4096, hv_div5, hv_div7, hv_2pow, hv_81, hv_r, hv_s, hv_Q0,
    Nat.factorization_prod (fun _ _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply] at hval
  omega

/- ### Seed-class dichotomy and divisibility helpers -/

theorem dvd17_of_mod_eight {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257_of_mod_sixteen {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem five_seed_classes {a : ℕ}
    (hd : ∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → a % (2 * d) ≠ d)
    (hD : ∀ d ∈ ({512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288} : Finset ℕ),
      a % (2 * d) ≠ d) :
    a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 16 = 8 ∨ 1048576 ∣ a := by
  by_cases e2 : a % 2 = 1
  · exact Or.inl e2
  apply Or.inr
  by_cases e4 : a % 4 = 2
  · exact Or.inl e4
  apply Or.inr
  by_cases e8 : a % 8 = 4
  · exact Or.inl e8
  apply Or.inr
  by_cases e16 : a % 16 = 8
  · exact Or.inl e16
  apply Or.inr
  have d4 : 16 ∣ a := by clear * - e2 e4 e8 e16; omega
  have d5 : 32 ∣ a := by have e := hd 16 (by decide) (by decide) (by decide); clear * - d4 e; omega
  have d6 : 64 ∣ a := by have e := hd 32 (by decide) (by decide) (by decide); clear * - d5 e; omega
  have d7 : 128 ∣ a := by have e := hd 64 (by decide) (by decide) (by decide); clear * - d6 e; omega
  have d8 : 256 ∣ a := by have e := hd 128 (by decide) (by decide) (by decide); clear * - d7 e; omega
  have d9 : 512 ∣ a := by have e := hd 256 (by decide) (by decide) (by decide); clear * - d8 e; omega
  have d10 : 1024 ∣ a := by have e := hD 512 (by decide); clear * - d9 e; omega
  have d11 : 2048 ∣ a := by have e := hD 1024 (by decide); clear * - d10 e; omega
  have d12 : 4096 ∣ a := by have e := hD 2048 (by decide); clear * - d11 e; omega
  have d13 : 8192 ∣ a := by have e := hD 4096 (by decide); clear * - d12 e; omega
  have d14 : 16384 ∣ a := by have e := hD 8192 (by decide); clear * - d13 e; omega
  have d15 : 32768 ∣ a := by have e := hD 16384 (by decide); clear * - d14 e; omega
  have d16 : 65536 ∣ a := by have e := hD 32768 (by decide); clear * - d15 e; omega
  have d17 : 131072 ∣ a := by have e := hD 65536 (by decide); clear * - d16 e; omega
  have d18 : 262144 ∣ a := by have e := hD 131072 (by decide); clear * - d17 e; omega
  have d19 : 524288 ∣ a := by have e := hD 262144 (by decide); clear * - d18 e; omega
  have d20 : 1048576 ∣ a := by have e := hD 524288 (by decide); clear * - d19 e; omega
  exact d20

theorem not_dvd_of_odd_mod_excl {a d : ℕ} (ha : a % 2 = 1) (hd_odd : Odd d)
    (hne : a % (2 * d) ≠ d) : ¬ d ∣ a := by
  intro hdiv
  obtain ⟨k, rfl⟩ := hdiv
  have hk_odd : Odd k := by
    have : Odd (d * k) := Nat.odd_iff.mpr ha
    exact (Nat.odd_mul.mp this).2
  obtain ⟨m, rfl⟩ := hk_odd
  apply hne
  have hd_pos : 0 < d := hd_odd.pos
  rw [show d * (2 * m + 1) = d + (2 * d) * m by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

theorem not_dvd_of_four_mod_excl {a k : ℕ} (ha : a % 8 = 4) (hk_odd : Odd k)
    (hne : a % (2 * (4 * k)) ≠ 4 * k) : ¬ k ∣ a := by
  intro hdiv
  obtain ⟨m, hm⟩ : ∃ m, a = 4 * m := ⟨a / 4, by omega⟩
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime k 4 := by
    have h2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨j, rfl⟩ := hk_odd; omega)
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (h2.pow_left 2).symm
  have hkm : k ∣ m := hcop.dvd_of_dvd_mul_left (hm ▸ hdiv)
  obtain ⟨q, rfl⟩ := hkm
  have hq_odd : Odd q := (Nat.odd_mul.mp hm_odd).2
  obtain ⟨t, rfl⟩ := hq_odd
  apply hne
  have hk_pos : 0 < k := hk_odd.pos
  rw [hm, show 4 * (k * (2 * t + 1)) = 4 * k + 2 * (4 * k) * t by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem not_dvd_of_eight_mod_excl {a k : ℕ} (ha : a % 16 = 8) (hk_odd : Odd k)
    (hne : a % (2 * (8 * k)) ≠ 8 * k) : ¬ k ∣ a := by
  intro hdiv
  obtain ⟨m, hm⟩ : ∃ m, a = 8 * m := ⟨a / 8, by omega⟩
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have hcop : Nat.Coprime k 8 := by
    have h2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr (by obtain ⟨j, rfl⟩ := hk_odd; omega)
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using (h2.pow_left 3).symm
  have hkm : k ∣ m := hcop.dvd_of_dvd_mul_left (hm ▸ hdiv)
  obtain ⟨q, rfl⟩ := hkm
  have hq_odd : Odd q := (Nat.odd_mul.mp hm_odd).2
  obtain ⟨t, rfl⟩ := hq_odd
  apply hne
  have hk_pos : 0 < k := hk_odd.pos
  rw [hm, show 8 * (k * (2 * t + 1)) = 8 * k + 2 * (8 * k) * t by ring,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem odd_pow_add_one_dvd {a d : ℕ} (ha : a % 2 = 1) (hd : d ∣ a) :
    2 ^ d + 1 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := hd
  have hk_odd : Odd k := (Nat.odd_mul.mp (Nat.odd_iff.mpr ha)).2
  simpa [pow_mul] using hk_odd.nat_add_dvd_pow_add_pow (2 ^ d) 1

theorem two_pow_even_not_three_dvd {a : ℕ} (he : a % 2 = 0) : ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = 2 * m := ⟨a / 2, by omega⟩
  clear he
  have h4 : 2 ^ (2 * m) % 3 = 1 := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  omega

/- ### Kernel-verified Fermat prime classification below 2^34 (adapted from X1Endpoint by @futurum-dev) -/

theorem iter_sq_mod_eq (q x s : ℕ) :
    (fun r => r ^ 2 % q)^[s] (x % q) = x ^ (2 ^ s) % q := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

theorem avoids_rec_sound (q f k r s : ℕ) (hr : r < q) (hs : s < f) (hk : 2 ^ s ∣ k)
    (ok : @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
      (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q))) f k r = true) :
    (fun t => t ^ 2 % q)^[s] r + 1 ≠ q := by
  induction f generalizing k r s with
  | zero => omega
  | succ f ih =>
    dsimp only at ok
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at ok
    cases s with
    | zero => simpa using ok.1
    | succ s =>
      rw [pow_succ, Nat.mul_comm] at hk
      obtain ⟨j, hj⟩ := hk
      have he : k % 2 = 0 := by rw [hj, Nat.mul_assoc]; omega
      have hd : 2 ^ s ∣ k / 2 := ⟨j, by rw [hj, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]⟩
      have ht := ih (k / 2) (r ^ 2 % q) s (Nat.mod_lt _ (by omega)) (by omega) hd
        (ok.2.resolve_left (by simpa using he))
      simpa [Function.iterate_succ_apply] using ht

theorem fermat_rows_block0 :
    (List.range' 0 512).all (fun i =>
      let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
  decide +kernel

theorem fermat_rows_block1 :
    (List.range' 512 512).all (fun i =>
      let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
  decide +kernel

theorem fermat_rows_block2 :
    (List.range' 1024 512).all (fun i =>
      let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
  decide +kernel

theorem fermat_rows_block3 :
    (List.range' 1536 512).all (fun i =>
      let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
  decide +kernel

theorem fermat_rows_block4 :
    (List.range' 2048 512).all (fun i =>
      let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
  decide +kernel

theorem fermat_rows_block5 :
    (List.range' 2560 512).all (fun i =>
      let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
  decide +kernel

theorem classify_small_fermat_mod3 {q t : ℕ}
    (ht : 20 ≤ t) (hp : q.Prime) (hq : q < 2 ^ 34) (hm : q % 3 = 2)
    (hd : q ∣ Nat.fermatNumber t) : q = 167772161 := by
  obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hp hd
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  let k := (2 * j) * 2 ^ s
  have hqk : q = 2097152 * k + 1 := by
    rw [hj]
    dsimp [k]
    rw [show 20 + s + 2 = 22 + s by omega, pow_add]
    ring
  have hpos : 0 < k := by have := hp.two_le; omega
  have hks : 2 ^ s ∣ k := dvd_mul_left _ _
  have hs : s < 19 := by
    by_contra! hs
    have h := (Nat.pow_le_pow_right (by decide : 0 < 2) hs).trans (Nat.le_of_dvd hpos hks)
    clear * - h hq hqk
    change 524288 ≤ k at h
    change q < 17179869184 at hq
    omega
  have hkm : k % 3 = 2 := by
    clear * - hm hqk
    rw [hqk, Nat.add_mod, Nat.mul_mod] at hm
    omega
  let i := k / 3
  have hki : k = 3 * i + 2 := by clear * - hkm; dsimp [i]; omega
  have hi : i < 2730 := by
    clear * - hki hq hqk
    change q < 17179869184 at hq
    omega
  have hrow : (let k := 3 * i + 2
      let q := 2097152 * k + 1
      q == 167772161 ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != q) && (k % 2 != 0 || ih (k / 2) (r ^ 2 % q)))
          19 k ((fun t => t ^ 2 % q)^[20] (2 % q))) = true := by
    clear * - hi
    by_cases h0 : i < 512
    · exact List.all_eq_true.mp fermat_rows_block0 i (by simpa [List.mem_range'_1] using And.intro (Nat.zero_le i) h0)
    by_cases h1 : i < 1024
    · exact List.all_eq_true.mp fermat_rows_block1 i (by simpa [List.mem_range'_1] using And.intro (by omega) (by omega))
    by_cases h2 : i < 1536
    · exact List.all_eq_true.mp fermat_rows_block2 i (by simpa [List.mem_range'_1] using And.intro (by omega) (by omega))
    by_cases h3 : i < 2048
    · exact List.all_eq_true.mp fermat_rows_block3 i (by simpa [List.mem_range'_1] using And.intro (by omega) (by omega))
    by_cases h4 : i < 2560
    · exact List.all_eq_true.mp fermat_rows_block4 i (by simpa [List.mem_range'_1] using And.intro (by omega) (by omega))
    exact List.all_eq_true.mp fermat_rows_block5 i (by simpa [List.mem_range'_1] using And.intro (by omega) (by omega))
  have hstep : ∀ (f m : ℕ), f = 19 → m = 20 →
      ((2097152 * (3 * i + 2) + 1 == 167772161) ||
        @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
          (fun _ ih k r => (r + 1 != (2097152 * (3 * i + 2) + 1)) &&
            (k % 2 != 0 || ih (k / 2) (r ^ 2 % (2097152 * (3 * i + 2) + 1))))
          f (3 * i + 2) ((fun t => t ^ 2 % (2097152 * (3 * i + 2) + 1))^[m] (2 % (2097152 * (3 * i + 2) + 1)))) = true →
      q = 167772161 := by
    intro f m hf hm20 hrow'
    rw [← hki, ← hqk] at hrow'
    simp only [Bool.or_eq_true, beq_iff_eq] at hrow'
    rcases hrow' with eq | h
    · exact eq
    exfalso
    have hr : (fun t => t ^ 2 % q)^[m] (2 % q) < q := by
      rw [iter_sq_mod_eq]
      exact Nat.mod_lt _ hp.pos
    have hsf : s < f := by clear * - hs hf; omega
    have hx := avoids_rec_sound q f k ((fun t => t ^ 2 % q)^[m] (2 % q)) s hr hsf hks h
    rw [← Function.iterate_add_apply, hm20, Nat.add_comm s 20, iter_sq_mod_eq] at hx
    change q ∣ 2 ^ (2 ^ (20 + s)) + 1 at hd
    have hrem := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod] at hrem
    have hlt := Nat.mod_lt (2 ^ (2 ^ (20 + s))) hp.pos
    have ho := hp.two_le
    have h1q : 1 < q := by clear * - ho; omega
    rw [Nat.mod_eq_of_lt h1q] at hrem
    clear * - hx hrem hlt ho
    by_cases he : 2 ^ (2 ^ (20 + s)) % q + 1 < q
    · rw [Nat.mod_eq_of_lt he] at hrem
      omega
    · omega
  exact hstep 19 20 rfl rfl hrow

theorem high_fermat_seed_exists {a : ℕ} (ha : a ≠ 0) (ha20 : 2 ^ 20 ∣ a) :
    ∃ t q : ℕ, 20 ≤ t ∧ q.Prime ∧ q % 3 = 2 ∧ q ∣ Nat.fermatNumber t ∧ q ∣ 2 ^ a + 1 := by
  obtain ⟨t, u, hu, he⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have ht : 20 ≤ t := by
    by_contra! hl
    have htp : 2 ^ (t + 1) ∣ 2 ^ 20 := pow_dvd_pow 2 hl
    have hdiv := htp.trans ha20
    rw [he, pow_succ] at hdiv
    have hu2 := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ t)).mp hdiv
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hu2)
  have hm : Nat.fermatNumber t % 3 = 2 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have h4 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    change (2 ^ (2 ^ (t + 1)) + 1) % 3 = 2
    rw [pow_succ', pow_mul]
    change 4 ^ (2 ^ t) + 1 ≡ 2 [MOD 3]
    simpa using (h4.pow (2 ^ t)).add_right 1
  obtain ⟨q, hp, hd, hm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ hm
  refine ⟨t, q, ht, hp, hm, hd, hd.trans ?_⟩
  simpa [Nat.fermatNumber, he, pow_mul] using hu.nat_add_dvd_pow_add_pow (2 ^ 2 ^ t) 1

/- ### Main reduction theorem -/

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨A1, hB1⟩ ⟨A2, hB2⟩ ⟨A3, hB3⟩ ⟨A4, hB4⟩
  refine ⟨max (max A1 A2) (max A3 A4), ?_⟩
  intro a ha hno5 hd hD hodd4 r s hr hs hrs hrx hsx hr5 hr7 hs7 hs5 Q hQ E
  let B : Finset ℕ := {5, 7, 23, 137, 547}
  let R : Finset ℕ := insert r (insert s Q)
  let P : Finset ℕ := B ∪ R
  obtain ⟨hP_prime, hP_eq⟩ := reconstruct_full hr hs hrs hrx hsx hr5 hs7 hQ E
  have hledger := exact_three_ledger hr hs hrx hsx hr5 hs7 hQ E
  obtain ⟨hcl, hmem, huniq, hfree, _, _, _, _⟩ :=
    facts (fun p hp => ⟨(hP_prime p hp).1, (hP_prime p hp).2.1⟩)
      (prime_dvd_prime_pow (z := 3) (e := 7) Nat.prime_three) hP_eq
  have hK3 : ∀ c : ℕ, c ≠ 3 → c ∉ ({3} : Finset ℕ) := by intro c hc; simpa using hc
  rcases five_seed_classes hd hD with hodd | hmod4 | hmod8 | hmod16 | hhigh
  · have h3seed : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_add_one hodd
    have hv3_seed : 1 ≤ (2 ^ a + 1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp h3seed
    have hnot_dvd_odd : ∀ d, 10 ≤ d → d ≤ 257 → Odd d → d ≠ 11 → d ≠ 13 → ¬ d ∣ a := by
      intro d hd10 hd257 hdodd hd11 hd13
      apply not_dvd_of_odd_mod_excl hodd hdodd
      exact hd d hd10 hd257 (by simp [hd11, hd13])
    have hnot27 : ¬ 27 ∣ a := hnot_dvd_odd 27 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnot_sq : ∀ p ∈ ({5, 7, 11, 13} : Finset ℕ), ¬ p ^ 2 ∣ a := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hnot_dvd_odd 25 (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hnot_dvd_odd 49 (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hnot_dvd_odd 121 (by decide) (by decide) (by decide) (by decide) (by decide)
      · exact hnot_dvd_odd 169 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsmall_card : (a.primeFactors.filter (· ≤ 257)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp q hq
      obtain ⟨hpF, hp257⟩ := mem_filter.mp hp
      obtain ⟨hqF, hq257⟩ := mem_filter.mp hq
      have hpp := Nat.prime_of_mem_primeFactors hpF
      have hqp := Nat.prime_of_mem_primeFactors hqF
      have hp_dvd := Nat.dvd_of_mem_primeFactors hpF
      have hq_dvd := Nat.dvd_of_mem_primeFactors hqF
      have hp_odd : Odd p := (Nat.odd_mul.mp (show Odd (p * (a / p)) by rw [Nat.mul_div_cancel' hp_dvd]; exact Nat.odd_iff.mpr hodd)).1
      have hq_odd : Odd q := (Nat.odd_mul.mp (show Odd (q * (a / q)) by rw [Nat.mul_div_cancel' hq_dvd]; exact Nat.odd_iff.mpr hodd)).1
      have hp_set : p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
        by_contra hnot
        have hp9 : p ≠ 9 := by rintro rfl; norm_num at hpp
        have hp_ge10 : 10 ≤ p := by
          have := hpp.two_le
          obtain ⟨j, hj⟩ := hp_odd
          simp only [mem_insert, mem_singleton, not_or] at hnot
          omega
        have hp11 : p ≠ 11 := fun h => by rw [h] at hnot; exact hnot (by decide)
        have hp13 : p ≠ 13 := fun h => by rw [h] at hnot; exact hnot (by decide)
        exact hnot_dvd_odd p hp_ge10 hp257 hp_odd hp11 hp13 hp_dvd
      have hq_set : q ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
        by_contra hnot
        have hq9 : q ≠ 9 := by rintro rfl; norm_num at hqp
        have hq_ge10 : 10 ≤ q := by
          have := hqp.two_le
          obtain ⟨j, hj⟩ := hq_odd
          simp only [mem_insert, mem_singleton, not_or] at hnot
          omega
        have hq11 : q ≠ 11 := fun h => by rw [h] at hnot; exact hnot (by decide)
        have hq13 : q ≠ 13 := fun h => by rw [h] at hnot; exact hnot (by decide)
        exact hnot_dvd_odd q hq_ge10 hq257 hq_odd hq11 hq13 hq_dvd
      by_contra hne
      have hpq_dvd : p * q ∣ a :=
        ((Nat.coprime_primes hpp hqp).mpr hne).mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
      simp only [mem_insert, mem_singleton] at hp_set hq_set
      rcases hp_set with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq_set with rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact hne rfl
        | exact hnot_dvd_odd _ (by decide) (by decide) (by decide) (by decide) (by decide) hpq_dvd
    have hforce19 : (9 ∣ a ∨ 11 ∣ a ∨ 13 ∣ a) → r = 19 := by
      have h19_imp_r : 19 ∈ P → r = 19 := by
        intro h19P
        rcases mem_union.mp h19P with h19B | h19R
        · exact absurd h19B (by decide)
        · simp only [R, mem_insert] at h19R
          rcases h19R with h19r | h19s | h19Q
          · exact h19r.symm
          · exact absurd (show 5 ∣ s + 1 by rw [← h19s]; decide) hs5
          · exact absurd (show 5 ∣ 19 + 1 by decide) (hQ 19 h19Q).2.2.2.2.1
      rintro (h9 | h11 | h13)
      · have h19_dvd : 19 ∣ 2 ^ a + 1 := (by decide : 19 ∣ 2 ^ 9 + 1).trans (odd_pow_add_one_dvd hodd h9)
        exact h19_imp_r (hmem 19 (by norm_num) (by decide) (hK3 19 (by decide)) h19_dvd)
      · have h683_dvd : 683 ∣ 2 ^ a + 1 := (by decide : 683 ∣ 2 ^ 11 + 1).trans (odd_pow_add_one_dvd hodd h11)
        have h683P : 683 ∈ P := hmem 683 (by norm_num) (by decide) (hK3 683 (by decide)) h683_dvd
        have h19P : 19 ∈ P := hcl 19 (by norm_num) (by decide) (hK3 19 (by decide)) 683 h683P (by decide)
        exact h19_imp_r h19P
      · have h2731_dvd : 2731 ∣ 2 ^ a + 1 := (by decide : 2731 ∣ 2 ^ 13 + 1).trans (odd_pow_add_one_dvd hodd h13)
        have h2731P : 2731 ∈ P := hmem 2731 (by norm_num) (by decide) (hK3 2731 (by decide)) h2731_dvd
        have h683P : 683 ∈ P := hcl 683 (by norm_num) (by decide) (hK3 683 (by decide)) 2731 h2731P (by decide)
        have h19P : 19 ∈ P := hcl 19 (by norm_num) (by decide) (hK3 19 (by decide)) 683 h683P (by decide)
        exact h19_imp_r h19P
    exact (hB1 a ha hodd hno5 hd (hodd4 hodd) h3seed hnot_dvd_odd hsmall_card hnot27 hnot_sq
      r s hr hs hrs hrx hsx hr5 hr7 hs7 hs5 hforce19 Q hQ hledger (by omega) E).trans
      ((le_max_left A1 A2).trans (le_max_left _ _))
  · exact absurd (five_dvd_two_pow_add_one hmod4) hno5
  · have h17_dvd : 17 ∣ 2 ^ a + 1 := dvd17_of_mod_eight hmod8
    have h17P : 17 ∈ P := hmem 17 (by norm_num) (by decide) (hK3 17 (by decide)) h17_dvd
    have h17_free : ∀ p ∈ P, ¬ 17 ∣ p + 1 := hfree 17 (by norm_num) (by decide) (hK3 17 (by decide)) h17_dvd
    have hr17 : r ≠ 17 := by intro h; rw [h] at hr5; exact absurd hr5 (by decide)
    have hs17 : s ≠ 17 := by intro h; rw [h] at hs7; exact absurd hs7 (by decide)
    have h17Q : 17 ∈ Q := by
      rcases mem_union.mp h17P with h17B | h17R
      · exact absurd h17B (by decide)
      · simp only [R, mem_insert] at h17R
        rcases h17R with h | h | hQ17
        · exact absurd h.symm hr17
        · exact absurd h.symm hs17
        · exact hQ17
    let Q' := Q.erase 17
    have hQ'1 : ∏ p ∈ Q, (p + 1) = 18 * ∏ p ∈ Q', (p + 1) :=
      (Finset.mul_prod_erase Q (fun p => p + 1) h17Q).symm
    have hQ'0 : ∏ p ∈ Q, p = 17 * ∏ p ∈ Q', p :=
      (Finset.mul_prod_erase Q (fun p => p) h17Q).symm
    have hE' : (2 ^ a + 1) * 8192 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q', (p + 1) =
        2 ^ (a + 1) * 153 * r * s * ∏ p ∈ Q', p := by
      rw [hQ'1, hQ'0] at E
      nlinarith only [E]
    have hv3_seed0 : (2 ^ a + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (two_pow_even_not_three_dvd (by omega))
    have hv3_18 : (17 + 1).factorization 3 = 2 := by
      have h18 : (18 : ℕ) = 2 * 3 ^ 2 := by norm_num
      rw [show (17 + 1 : ℕ) = 18 by norm_num, h18, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
        Nat.factorization_pow_self Nat.prime_three, zero_add]
    have hsumQ : ∑ p ∈ Q, (p + 1).factorization 3 = 2 + ∑ p ∈ Q', (p + 1).factorization 3 := by
      rw [← Finset.add_sum_erase Q (fun p => (p + 1).factorization 3) h17Q, hv3_18]
    have hledger2 : (r + 1).factorization 3 + (s + 1).factorization 3 +
        ∑ p ∈ Q', (p + 1).factorization 3 = 2 := by omega
    have hodd_excl : ∀ k, 3 ≤ k → k ≤ 63 → Odd k → ¬ k ∣ a := by
      intro k hk3 hk63 hkodd
      apply not_dvd_of_four_mod_excl hmod8 hkodd
      exact hd (4 * k) (by omega) (by omega) (by simp only [mem_insert, mem_singleton, not_or]; omega)
    have hr_not : r ∉ ({2, 3, 5, 7, 17, 23, 137, 547} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or] at hrx ⊢
      tauto
    have hs_not : s ∉ ({2, 3, 5, 7, 17, 23, 137, 547} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or] at hsx ⊢
      tauto
    have hrP : r ∈ P := mem_union_right B (mem_insert_self r _)
    have hsP : s ∈ P := mem_union_right B (mem_insert_of_mem (mem_insert_self s Q))
    have hQ'prop : ∀ p ∈ Q', p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2, 3, 5, 7, 17, 23, 137, 547} : Finset ℕ) ∧
        ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 17 ∣ p + 1 := by
      intro p hp
      obtain ⟨hp17, hpQ⟩ := mem_erase.mp hp
      obtain ⟨hpp, hpr, hps, hpx, hp5, hp7⟩ := hQ p hpQ
      have hpP : p ∈ P := mem_union_right B (mem_insert_of_mem (mem_insert_of_mem hpQ))
      refine ⟨hpp, hpr, hps, ?_, hp5, hp7, h17_free p hpP⟩
      simp only [mem_insert, mem_singleton, not_or] at hpx ⊢
      tauto
    exact (hB2 a ha hmod8 hno5 hd hodd_excl r s hr hs hrs hr_not hs_not hr5 hr7
      (h17_free r hrP) hs7 hs5 (h17_free s hsP) Q' hQ'prop hledger2 hE').trans
      ((le_max_right A1 A2).trans (le_max_left _ _))
  · have h257_dvd : 257 ∣ 2 ^ a + 1 := dvd257_of_mod_sixteen hmod16
    have h257P : 257 ∈ P := hmem 257 (by norm_num) (by decide) (hK3 257 (by decide)) h257_dvd
    have h43P : 43 ∈ P := hcl 43 (by norm_num) (by decide) (hK3 43 (by decide)) 257 h257P (by decide)
    have h11P : 11 ∈ P := hcl 11 (by norm_num) (by decide) (hK3 11 (by decide)) 43 h43P (by decide)
    have h257_free : ∀ p ∈ P, ¬ 257 ∣ p + 1 := hfree 257 (by norm_num) (by decide) (hK3 257 (by decide)) h257_dvd
    have h43_uniq : ∀ p ∈ P, 43 ∣ p + 1 → p = 257 := fun p hp h =>
      huniq 43 (by norm_num) (by decide) (hK3 43 (by decide)) p hp 257 h257P h (by decide)
    have h11_uniq : ∀ p ∈ P, 11 ∣ p + 1 → p = 43 := fun p hp h =>
      huniq 11 (by norm_num) (by decide) (hK3 11 (by decide)) p hp 43 h43P h (by decide)
    have hQ_mem : ∀ x ∈ ({11, 43, 257} : Finset ℕ), x ∈ P → x ≠ r ∧ x ≠ s ∧ x ∈ Q := by
      intro x hx hxP
      have hx5 : ¬ 5 ∣ x + 1 := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      have hx7 : ¬ 7 ∣ x + 1 := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      have hxB : x ∉ B := by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> decide
      have hxr : x ≠ r := fun h => hx5 (h ▸ hr5)
      have hxs : x ≠ s := fun h => hx7 (h ▸ hs7)
      refine ⟨hxr, hxs, ?_⟩
      rcases mem_union.mp hxP with hB | hR
      · exact absurd hB hxB
      · simp only [R, mem_insert] at hR
        rcases hR with h | h | hxQ
        · exact absurd h hxr
        · exact absurd h hxs
        · exact hxQ
    obtain ⟨h11r, h11s, h11Q⟩ := hQ_mem 11 (by decide) h11P
    obtain ⟨h43r, h43s, h43Q⟩ := hQ_mem 43 (by decide) h43P
    obtain ⟨h257r, h257s, h257Q⟩ := hQ_mem 257 (by decide) h257P
    let K : Finset ℕ := {11, 43, 257}
    let Q' : Finset ℕ := Q \ K
    have hKQ : K ⊆ Q := by
      intro x hx
      simp only [K, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hQ'1 : ∏ p ∈ Q, (p + 1) = 136224 * ∏ p ∈ Q', (p + 1) := by
      rw [← prod_sdiff hKQ, mul_comm]
      have : (∏ p ∈ K, (p + 1)) = 136224 := by decide
      rw [this]
    have hQ'0 : ∏ p ∈ Q, p = 121561 * ∏ p ∈ Q', p := by
      rw [← prod_sdiff hKQ, mul_comm]
      have : (∏ p ∈ K, p) = 121561 := by decide
      rw [this]
    have hE' : (2 ^ a + 1) * 131072 * ((r + 1) / 5) * ((s + 1) / 7) * ∏ p ∈ Q', (p + 1) =
        2 ^ (a + 1) * 2313 * r * s * ∏ p ∈ Q', p := by
      rw [hQ'1, hQ'0] at E
      nlinarith only [E]
    have hv3_seed0 : (2 ^ a + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (two_pow_even_not_three_dvd (by omega))
    have hv3_12 : (11 + 1).factorization 3 = 1 := by
      have : (12 : ℕ) = 4 * 3 := by norm_num
      rw [show (11 + 1 : ℕ) = 12 by norm_num, this, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 4),
        Nat.prime_three.factorization_self, zero_add]
    have hv3_44 : (43 + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hv3_258 : (257 + 1).factorization 3 = 1 := by
      have : (258 : ℕ) = 86 * 3 := by norm_num
      rw [show (257 + 1 : ℕ) = 258 by norm_num, this, Nat.factorization_mul (by decide) (by decide),
        Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 86),
        Nat.prime_three.factorization_self, zero_add]
    have hsumK : ∑ p ∈ K, (p + 1).factorization 3 = 2 := by
      simp only [K, sum_insert (by decide : 11 ∉ ({43, 257} : Finset ℕ)),
        sum_insert (by decide : 43 ∉ ({257} : Finset ℕ)), sum_singleton, hv3_12, hv3_44, hv3_258]
      decide
    have hsumQ : ∑ p ∈ Q, (p + 1).factorization 3 = 2 + ∑ p ∈ Q', (p + 1).factorization 3 := by
      rw [← sum_sdiff hKQ, hsumK, add_comm]
    have hledger2 : (r + 1).factorization 3 + (s + 1).factorization 3 +
        ∑ p ∈ Q', (p + 1).factorization 3 = 2 := by omega
    have hodd_excl : ∀ k, 3 ≤ k → k ≤ 31 → Odd k → ¬ k ∣ a := by
      intro k hk3 hk31 hkodd
      apply not_dvd_of_eight_mod_excl hmod16 hkodd
      exact hd (8 * k) (by omega) (by omega) (by simp only [mem_insert, mem_singleton, not_or]; omega)
    have hr_not : r ∉ ({2, 3, 5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or] at hrx ⊢
      refine ⟨hrx.1, hrx.2.1, hrx.2.2.1, hrx.2.2.2.1, h11r.symm, hrx.2.2.2.2.1,
        h43r.symm, hrx.2.2.2.2.2.1, h257r.symm, hrx.2.2.2.2.2.2⟩
    have hs_not : s ∉ ({2, 3, 5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton, not_or] at hsx ⊢
      refine ⟨hsx.1, hsx.2.1, hsx.2.2.1, hsx.2.2.2.1, h11s.symm, hsx.2.2.2.2.1,
        h43s.symm, hsx.2.2.2.2.2.1, h257s.symm, hsx.2.2.2.2.2.2⟩
    have hrP : r ∈ P := mem_union_right B (mem_insert_self r _)
    have hsP : s ∈ P := mem_union_right B (mem_insert_of_mem (mem_insert_self s Q))
    have hclosed_rs : ∀ x ∈ ({11, 43, 257} : Finset ℕ), ¬ x ∣ r + 1 ∧ ¬ x ∣ s + 1 := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨fun h => h43r (h11_uniq r hrP h).symm, fun h => h43s (h11_uniq s hsP h).symm⟩
      · exact ⟨fun h => h257r (h43_uniq r hrP h).symm, fun h => h257s (h43_uniq s hsP h).symm⟩
      · exact ⟨h257_free r hrP, h257_free s hsP⟩
    have hQ'prop : ∀ p ∈ Q', p.Prime ∧ p ≠ r ∧ p ≠ s ∧
        p ∉ ({2, 3, 5, 7, 11, 23, 43, 137, 257, 547} : Finset ℕ) ∧
        ¬ 5 ∣ p + 1 ∧ ¬ 7 ∣ p + 1 ∧ ¬ 11 ∣ p + 1 ∧ ¬ 43 ∣ p + 1 ∧ ¬ 257 ∣ p + 1 := by
      intro p hp
      obtain ⟨hpQ, hpK⟩ := mem_sdiff.mp hp
      obtain ⟨hpp, hpr, hps, hpx, hp5, hp7⟩ := hQ p hpQ
      have hpP : p ∈ P := mem_union_right B (mem_insert_of_mem (mem_insert_of_mem hpQ))
      simp only [K, mem_insert, mem_singleton, not_or] at hpK
      refine ⟨hpp, hpr, hps, ?_, hp5, hp7,
        fun h => hpK.2.1 (h11_uniq p hpP h),
        fun h => hpK.2.2 (h43_uniq p hpP h),
        h257_free p hpP⟩
      simp only [mem_insert, mem_singleton, not_or] at hpx ⊢
      refine ⟨hpx.1, hpx.2.1, hpx.2.2.1, hpx.2.2.2.1, hpK.1, hpx.2.2.2.2.1,
        hpK.2.1, hpx.2.2.2.2.2.1, hpK.2.2, hpx.2.2.2.2.2.2⟩
    exact (hB3 a ha hmod16 hno5 hd hodd_excl r s hr hs hrs hr_not hs_not hr5 hr7 hs7 hs5
      hclosed_rs Q' hQ'prop hledger2 hE').trans
      ((le_max_left A3 A4).trans (le_max_right _ _))
  · have ha20 : 2 ^ 20 ∣ a := by simpa using hhigh
    have hv3_seed0 : (2 ^ a + 1).factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (two_pow_even_not_three_dvd (by obtain ⟨m, rfl⟩ := hhigh; omega))
    have hledger4 : (r + 1).factorization 3 + (s + 1).factorization 3 +
        ∑ p ∈ Q, (p + 1).factorization 3 = 4 := by omega
    obtain ⟨t, q, ht, hqp, hqm, hqF, hqseed⟩ := high_fermat_seed_exists (by omega) ha20
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.odd_fermatNumber t).not_two_dvd_nat hqF
    have hqP : q ∈ P := hmem q hqp hq2 (hK3 q (by omega)) hqseed
    have hq_ge : 2 ^ 34 ≤ q := by
      by_contra! hlt
      have hq_eq : q = 167772161 := classify_small_fermat_mod3 ht hqp hlt hqm hqF
      rw [hq_eq] at hqP
      have hp1 : 27962027 ∈ P := hcl 27962027 (by norm_num) (by decide) (hK3 _ (by decide)) 167772161 hqP (by decide)
      have hp2 : 7541 ∈ P := hcl 7541 (by norm_num) (by decide) (hK3 _ (by decide)) 27962027 hp1 (by decide)
      have hp3 : 419 ∈ P := hcl 419 (by norm_num) (by decide) (hK3 _ (by decide)) 7541 hp2 (by decide)
      rcases mem_union.mp hp3 with h419B | h419R
      · exact absurd h419B (by decide)
      · simp only [R, mem_insert] at h419R
        rcases h419R with h419r | h419s | h419Q
        · exact hr7 (show 7 ∣ r + 1 by rw [← h419r]; decide)
        · exact hs5 (show 5 ∣ s + 1 by rw [← h419s]; decide)
        · exact (hQ 419 h419Q).2.2.2.2.1 (by decide)
    have hqR : q ∈ R := by
      rcases mem_union.mp hqP with hqB | hqR
      · have hle : q ≤ 547 := by
          simp only [B, mem_insert, mem_singleton] at hqB
          rcases hqB with rfl | rfl | rfl | rfl | rfl <;> decide
        omega
      · exact hqR
    have hq_free : ∀ p ∈ R, ¬ q ∣ p + 1 := fun p hp =>
      hfree q hqp hq2 (hK3 q (by omega)) hqseed p (mem_union_right B hp)
    have hq_22 : 2 ^ 22 ∣ q - 1 := by
      obtain ⟨j, hj⟩ := Nat.fermat_primeFactors_one_lt t q (by omega) hqp hqF
      have h22 : 2 ^ 22 ∣ 2 ^ (t + 2) := pow_dvd_pow 2 (by omega)
      rw [hj, Nat.add_sub_cancel]
      first | exact dvd_mul_of_dvd_left h22 _ | exact dvd_mul_of_dvd_right h22 _
    have hr_not_sQ : r ∉ insert s Q := by
      simp only [mem_insert, not_or]
      exact ⟨hrs, fun hrQ => (hQ r hrQ).2.1 rfl⟩
    have hs_not_Q : s ∉ Q := fun hsQ => (hQ s hsQ).2.2.1 rfl
    have hsumR : ∑ p ∈ R, (p + 1).factorization 3 = 4 := by
      change ∑ p ∈ insert r (insert s Q), (p + 1).factorization 3 = 4
      rw [sum_insert hr_not_sQ, sum_insert hs_not_Q]
      omega
    have hq3_val : 1 ≤ (q + 1).factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization (Nat.succ_ne_zero q)).mp
        (Nat.dvd_of_mod_eq_zero (by omega))
    have hsumR_erase : ∑ p ∈ R.erase q, (p + 1).factorization 3 ≤ 3 := by
      have h := Finset.add_sum_erase R (fun p => (p + 1).factorization 3) hqR
      omega
    have hwit : ∃ q ∈ R, 2 ^ 34 ≤ q ∧ q % 3 = 2 ∧ 2 ^ 22 ∣ q - 1 ∧
        q ∣ 2 ^ a + 1 ∧ (∀ p ∈ R, ¬ q ∣ p + 1) ∧
        ∑ p ∈ R.erase q, (p + 1).factorization 3 ≤ 3 :=
      ⟨q, hqR, hq_ge, hqm, hq_22, hqseed, hq_free, hsumR_erase⟩
    exact (hB4 a ha hhigh hno5 r s hr hs hrs hrx hsx hr5 hr7 hs7 hs5 Q hQ hledger4 hwit E).trans
      ((le_max_right A3 A4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R2
