import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2
import Mathlib.Tactic

-- Reduction Erdos396.erdos_396.R4.H2.R2.H2.R2 of step Erdos396.erdos_396.R4.H2.R2.H2
-- Credit: @JustinFleenor

/-!
# Extended `2k + 2` Primorial Alignment, Exact Low-Digit Carry Vanishing, and High-Digit Block Injection

Reduces `OMA.R_Erdos396_erdos_396_R4_H2_R2.H2` (existence of `n > k` with `p ^ (k + 1) ∣ n + 1` for
`p ≤ k + 1` and `v_p(n - i)` bounded by the base-`p` carry count of `n + n` for `p > k + 1`) via
an exact low-digit carry-vanishing theorem and extended primorial alignment up to `2 * k + 2`:

Unconditionally proved below:
1. `low_digits_no_carry_of_pow_dvd_shift`: for any prime `p > 2 * k`, shift `i ≤ k` (`k < n`), and
   `p ^ e ∣ n - i`, every digit position `1 ≤ j ≤ e` satisfies `n % p ^ j = i`, hence
   `2 * (n % p ^ j) = 2 * i < p ≤ p ^ j` and produces zero carry in `n + n`.
2. `truncated_carry_filter_eq`: consequently, for `p > 2 * k` and `p ^ e ∣ n - i`, the carry set
   of `n + n` over `Icc 1 (Nat.log p (2 * n))` is identically equal to the truncated carry set
   over `Icc (e + 1) (Nat.log p (2 * n))` (which in particular forces `p ^ (2 * e) ≤ 2 * n`, proved
   in `pow_two_mul_le_two_mul_of_truncated_carries`).

This splits `OMA.R_Erdos396_erdos_396_R4_H2_R2.H2` into:
- `H1`: Extended primorial-power progression `n = m * M - 1` (`M = ∏_{p ≤ 2k + 2} p^(k + 1)`),
  which simultaneously satisfies `k < n`, `p ^ (k + 1) ∣ n + 1` for `p ≤ k + 1`, and complete
  prime-factor avoidance `(n - i).factorization p = 0` on the medium band `k + 1 < p ≤ 2 * k + 2`.
- `H2`: Multi-digit upper-half base-`p` digit carry injection above `e`: any `J` digit positions
  `r ≥ e + 1` with `p ≤ 2 * ((n / p ^ (r - 1)) % p)` automatically lie in `Icc (e + 1) (log_p (2n))`
  and each trigger a carry `p ^ r ≤ 2 * (n % p ^ r)`.
- `H3`: Existence of `m ≥ 1` providing `e` upper-half base-`p` digits above `e` for every prime
  `p > 2 * k + 2` dividing `n - i`.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2

open Finset
open scoped Classical BigOperators

/-- Extended primorial-power progression alignment up to `2 * k + 2`: for every `k` and `m ≥ 1`,
`n = m * (∏_{p ≤ 2k + 2} p^(k + 1)) - 1` satisfies `k < n`, aligns `n + 1` modulo `p ^ (k + 1)`
for `p ≤ k + 1`, and eliminates all prime divisors in `(k + 1, 2 * k + 2]` across `n - i` (`i ≤ k`). -/
def H1 : Prop :=
  ∀ k m : ℕ, 1 ≤ m →
    let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
    let n := m * M - 1
    k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k + 2 →
        ∀ i : ℕ, i ≤ k → (n - i).factorization p = 0)

/-- Multi-position upper-half base-`p` digit carry lower bound above `e`: any finset `J` of indices
`r ≥ e + 1` whose `(r - 1)`-st base-`p` digit of `n` is at least `⌈p / 2⌉` injects into the
truncated carry set of `n + n` over `Icc (e + 1) (Nat.log p (2 * n))`. -/
def H2 : Prop :=
  ∀ (p n e : ℕ) (J : Finset ℕ), p.Prime →
    (∀ r ∈ J, e + 1 ≤ r ∧ p ≤ 2 * ((n / p ^ (r - 1)) % p)) →
    J.card ≤ ((Finset.Icc (e + 1) (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- Truncated high-digit carry core above `2 * k + 2`: on the progression `n = m * M - 1`, some
`m ≥ 1` ensures that every prime `p > 2 * k + 2` dividing `n - i` (`i ≤ k`) sees at least
`e = (n - i).factorization p` upper-half base-`p` digits of `n` strictly above digit index `e`. -/
def H3 : Prop :=
  ∀ k : ℕ,
    let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ p : ℕ, p.Prime → 2 * k + 2 < p →
        ∀ i : ℕ, i ≤ k → p ∣ (m * M - 1) - i →
          let n := m * M - 1
          let e := (n - i).factorization p
          ∃ J : Finset ℕ, e ≤ J.card ∧
            ∀ r ∈ J, e + 1 ≤ r ∧ p ≤ 2 * ((n / p ^ (r - 1)) % p)

/-- Exact low-digit carry vanishing: if `2 * k < p`, `i ≤ k < n`, and `p ^ e ∣ n - i`, then no
carry occurs in `n + n` at any base-`p` position `1 ≤ j ≤ e`. -/
theorem low_digits_no_carry_of_pow_dvd_shift {k n p i e j : ℕ}
    (hp : 2 * k < p) (hi : i ≤ k) (hkn : k < n)
    (hdvd : p ^ e ∣ n - i) (hj : j ∈ Finset.Icc 1 e) :
    ¬ (p ^ j ≤ 2 * (n % p ^ j)) := by
  obtain ⟨hj1, hje⟩ := Finset.mem_Icc.mp hj
  obtain ⟨q, hq⟩ := (Nat.pow_dvd_pow p hje).trans hdvd
  have hp_le_pow : p ≤ p ^ j := Nat.le_self_pow (by omega) p
  have hi_lt : i < p ^ j := by omega
  have hn_eq : n = i + p ^ j * q := by omega
  have hmod : n % p ^ j = i := by
    rw [hn_eq, mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi_lt]
  rw [hmod]
  omega

/-- Exact truncation of the carry range above `e` when `p > 2 * k` and `p ^ e ∣ n - i`. -/
theorem truncated_carry_filter_eq {k n p i e : ℕ}
    (hp : 2 * k < p) (hi : i ≤ k) (hkn : k < n) (hdvd : p ^ e ∣ n - i) :
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) =
      ((Finset.Icc (e + 1) (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hj1, hjL⟩, hcarry⟩
    refine ⟨⟨?_, hjL⟩, hcarry⟩
    by_contra hlt
    exact low_digits_no_carry_of_pow_dvd_shift hp hi hkn hdvd
      (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) hcarry
  · rintro ⟨⟨hje, hjL⟩, hcarry⟩
    exact ⟨⟨by omega, hjL⟩, hcarry⟩

/-- Necessary `p ^ (2 * e) ≤ 2 * n` growth bound whenever `e` carries occur above position `e`. -/
theorem pow_two_mul_le_two_mul_of_truncated_carries {p n e : ℕ} (_hp : p.Prime) (hn : 0 < n)
    (hcard : e ≤ ((Finset.Icc (e + 1) (Nat.log p (2 * n))).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) :
    p ^ (2 * e) ≤ 2 * n := by
  have hle : e ≤ (Finset.Icc (e + 1) (Nat.log p (2 * n))).card :=
    hcard.trans (Finset.card_le_card (Finset.filter_subset _ _))
  rw [Nat.card_Icc] at hle
  have hlog : 2 * e ≤ Nat.log p (2 * n) := by omega
  exact Nat.pow_le_of_le_log (by omega) hlog

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R4_H2_R2.H2 := by
  intro h1 h2 h3 k
  obtain ⟨m, hm1, hlarge⟩ := h3 k
  obtain ⟨hkn, hsmall, hmed⟩ := h1 k m hm1
  let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
  let n := m * M - 1
  change k < n at hkn
  refine ⟨n, hkn, hsmall, fun p hp hpk i hi => ?_⟩
  by_cases hp2 : p ≤ 2 * k + 2
  · have h0 : (n - i).factorization p = 0 := hmed p hp hpk hp2 i hi
    rw [h0]
    exact Nat.zero_le _
  · by_cases hdvd : p ∣ n - i
    · have hpe : p ^ (n - i).factorization p ∣ n - i := Nat.ordProj_dvd (n - i) p
      rw [truncated_carry_filter_eq (by omega : 2 * k < p) hi hkn hpe]
      obtain ⟨J, heJ, hJ⟩ := hlarge p hp (by omega) i hi hdvd
      exact heJ.trans (h2 p n ((n - i).factorization p) J hp hJ)
    · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2
