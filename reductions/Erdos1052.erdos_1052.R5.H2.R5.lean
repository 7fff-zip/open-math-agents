import OMAReductions.R_Erdos1052_erdos_1052_R5
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R5.H2.R5 of step Erdos1052.erdos_1052.R5.H2
-- Credit: @JustinFleenor

/-!
# Largest-Prime Predator Reduction, Odd-Core Multiplicity Lower Bound, and Exact `P`-Free Shift Divisibility

Reduces `OMA.R_Erdos1052_erdos_1052_R5.H2` (every prime factor `q ∣ n` satisfies
`q ≤ 2 * padicValNat 2 n` for large `padicValNat 2 n`) by concentrating on the unique largest
prime factor `P = n.primeFactors.max'` of `n`:

Unconditionally proved below:
1. `shift_primeFactors_lt_max`: if `P` is the largest prime factor of `n` and
   `1 + P ^ n.factorization P ∣ n / P ^ n.factorization P`, then `1 + P ^ n.factorization P` is
   strictly `(P - 1)`-smooth — every prime factor `r` of `1 + P ^ n.factorization P` lies in
   `n.primeFactors` and satisfies `r < P`.
2. `main`: once `P ≤ 2 * padicValNat 2 n` holds for the maximum prime factor `P` of `n`, every
   prime factor `q ∣ n` satisfies `q ≤ P ≤ 2 * padicValNat 2 n`.

This splits `OMA.R_Erdos1052_erdos_1052_R5.H2` into:
- `H1`: every unitary perfect number with `2 ≤ padicValNat 2 n` has at least two distinct odd
  prime factors (`2 ≤ (n.primeFactors.erase 2).card`), ruling out `n = 2 ^ a * p ^ e` (`a ≥ 2`)
  via `(2 ^ a - 1) * (p ^ e - 1) = 2`.
- `H2`: when `2 ≤ (n.primeFactors.erase 2).card`, every odd prime factor `q` of `n` satisfies
  exact `q`-free cofactor divisibility `1 + q ^ n.factorization q ∣ n / q ^ n.factorization q`
  (improving `1 + q ^ e ∣ 2 * n` by absorbing the factor of `2` from a second odd prime factor).
- `H3`: bounding the unique largest prime factor `P` of `n` by `2 * padicValNat 2 n` given exact
  cofactor divisibility `1 + P ^ e ∣ n / P ^ e` and strict `(P - 1)`-smoothness of `1 + P ^ e`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R5

open Finset

/-- Every unitary perfect number with `padicValNat 2 n ≥ 2` has at least two distinct odd prime
factors (`n = 6` at `padicValNat 2 6 = 1` is the unique unitary perfect number with at most one
odd prime factor). -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ padicValNat 2 n →
    2 ≤ (n.primeFactors.erase 2).card

/-- Exact `q`-free cofactor divisibility: whenever a unitary perfect number `n` has at least two
distinct odd prime factors, every odd prime factor `q` of `n` satisfies
`1 + q ^ n.factorization q ∣ n / q ^ n.factorization q` (without an extra factor of `2`). -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ≤ (n.primeFactors.erase 2).card →
    ∀ q ∈ n.primeFactors.erase 2,
      1 + q ^ n.factorization q ∣ n / q ^ n.factorization q

/-- Largest-prime smooth-shift core: for sufficiently large `padicValNat 2 n`, the maximum prime
factor `P` of `n` satisfies `P ≤ 2 * padicValNat 2 n` given `1 + P ^ e ∣ n / P ^ e` and that every
prime factor of `1 + P ^ e` divides `n` and is strictly smaller than `P`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n →
    max A 1 < padicValNat 2 n →
    P ∈ n.primeFactors → P ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    1 + P ^ n.factorization P ∣ n / P ^ n.factorization P →
    (∀ r : ℕ, r.Prime → r ∣ 1 + P ^ n.factorization P → r ∈ n.primeFactors ∧ r < P) →
    P ≤ 2 * padicValNat 2 n

/-- Every prime factor `r` of `1 + P ^ n.factorization P` for the largest prime factor `P` of `n`
belongs to `n.primeFactors` and is strictly less than `P`. -/
theorem shift_primeFactors_lt_max {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ q ∈ n.primeFactors, q ≤ P)
    (hdvd_quot : 1 + P ^ n.factorization P ∣ n / P ^ n.factorization P) :
    ∀ r : ℕ, r.Prime → r ∣ 1 + P ^ n.factorization P → r ∈ n.primeFactors ∧ r < P := by
  intro r hrP hr_shift
  have hquot_dvd_n : n / P ^ n.factorization P ∣ n :=
    Nat.div_dvd_of_dvd (Nat.ordProj_dvd n P)
  have hr_n : r ∣ n := hr_shift.trans (hdvd_quot.trans hquot_dvd_n)
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hr_n, hn.2.ne'⟩
  refine ⟨hr_mem, lt_of_le_of_ne (hmax r hr_mem) ?_⟩
  rintro rfl
  have hPP : r.Prime := Nat.prime_of_mem_primeFactors hP
  have he_pos : 0 < n.factorization r :=
    hPP.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hP)
  have hr_pow : r ∣ r ^ n.factorization r := dvd_pow_self r he_pos.ne'
  have hsub : (1 + r ^ n.factorization r) - r ^ n.factorization r = 1 := by omega
  have hr_one : r ∣ 1 := hsub ▸ Nat.dvd_sub hr_shift hr_pow
  exact hPP.not_dvd_one hr_one

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5.H2 := by
  intro h1 h2 h3
  obtain ⟨A, h3'⟩ := h3
  refine ⟨max A 1, fun n hn ha q hqP hqn => ?_⟩
  have ha2 : 2 ≤ padicValNat 2 n := by omega
  have hcard2 : 2 ≤ (n.primeFactors.erase 2).card := h1 n hn ha2
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < (n.primeFactors.erase 2).card)
  obtain ⟨hr0_ne2, hr0_mem⟩ := Finset.mem_erase.mp hr0
  have hne : n.primeFactors.Nonempty := ⟨r0, hr0_mem⟩
  let P := n.primeFactors.max' hne
  have hPmem : P ∈ n.primeFactors := Finset.max'_mem _ hne
  have hPmax : ∀ x ∈ n.primeFactors, x ≤ P := fun x hx => Finset.le_max' _ x hx
  have hr0_ge3 : 3 ≤ r0 :=
    lt_of_le_of_ne (Nat.prime_of_mem_primeFactors hr0_mem).two_le hr0_ne2.symm
  have hP_ge3 : 3 ≤ P := hr0_ge3.trans (hPmax r0 hr0_mem)
  have hPne2 : P ≠ 2 := by omega
  have hdvd_quot := h2 n hn hcard2 P (Finset.mem_erase.mpr ⟨hPne2, hPmem⟩)
  have hPbound : P ≤ 2 * padicValNat 2 n :=
    h3' n P hn ha hPmem hPne2 hPmax hdvd_quot (shift_primeFactors_lt_max hn hPmem hPmax hdvd_quot)
  exact (hPmax q (Nat.mem_primeFactors.mpr ⟨hqP, hqn, hn.2.ne'⟩)).trans hPbound

end OMA.R_Erdos1052_erdos_1052_R5_H2_R5
