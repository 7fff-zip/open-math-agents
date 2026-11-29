import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4
import Mathlib

-- Reduction Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41 of step Erdos396.erdos_396.R2.H2.R3.H2.R4.H2
-- Credit: @Hankyone

/-!
# Erdős 396, higher-scale jump sieve: a digit sieve that removes every prime below a cutoff

The step asks, on a progression `n = M * (t + 1) - 1` with `M` composed of primes `≤ B` and
`B ≥ 2 k + 2`, for more than `(k + 1) * (T / B + sqrt (M * T) + 1)` parameters `t < T` at which
every prime `p > B` dividing some `n - i` (`i ≤ k`) has a Legendre quotient jump
`2 * (n / p ^ j) < (2 * n) / p ^ j` at a scale `j ≥ 2`.

For such a prime the lowest base-`p` digit of `n` is `i ≤ k < p / 2`, so by Kummer's theorem a
jump at a scale `j ≥ 2` exists exactly when `p` divides `C(2n, n)`, and it fails only if no
base-`p` digit of `n` reaches `p / 2`. Ask this of the `R` digits above the lowest. Then
`n mod p ^ (R + 1)` lies in a box of at most `((p + 1) / 2) ^ R` residues, and since `p ∤ M` each
residue is hit by at most `T / p ^ (R + 1) + 1` parameters `t < T`. So a small prime, which has
many digits, fails on a proportion about `2 ^ (-R) / p` of the parameters, and the number of
digits `R = R p` may be chosen prime by prime.

* `H1` (a lemma, Kummer plus equidistribution of the progression modulo `p ^ (R + 1)`): for one
  prime `p ∤ M` and one shift `i < p`, the parameters `t < T` with `p ∣ n - i` and
  `p ∤ C(2n, n)` number at most `T / p ^ (R + 1) + 1` times the size of the digit box.
* `H2` (a lemma, counting digit strings): the digit box has at most `((p + 1) / 2) ^ R` elements.
* `H3` (the remaining core): the step itself, but the good set `G` only has to produce the jump
  at the primes `p > Y` for a cutoff `Y` of one's choice; the price is that `G` must also beat the
  explicit digit-sieve loss
  `(k + 1) * ∑_{B < p ≤ Y} (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ (R p)`.

The gain over the step: all primes in `(B, Y]` are gone from the condition. With `R p` about
`log T / log p - 1` the loss of the band `p ≤ T ^ (1 / (r + 1))` is of order `T / 2 ^ r`, so the
core now concerns only primes that are a fixed power of `T`, each with a bounded number of
base-`p` digits. Taking `Y = B` gives back the step, so nothing is lost. `main` removes the bad
parameters from `G` and, for the primes `p ≤ Y`, turns `p ∣ C(2n, n)` back into a jump at a scale
`j ≥ 2` (the converse direction of Kummer's theorem, proved below).
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41

open Finset

/-- One prime, one shift: the parameters where `p` divides `n - i` but not `C(2n, n)` are confined
to the residues of a digit box modulo `p ^ (R + 1)`, each hit at most `T / p ^ (R + 1) + 1`
times. -/
def H1 : Prop :=
  ∀ M T p R i : ℕ, p.Prime → ¬ p ∣ M → i < p → i < M →
    ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R + 1) + 1) *
        ((range (p ^ (R + 1))).filter fun c =>
          c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card

/-- The digit box: residues modulo `p ^ (R + 1)` with last digit `i` and the next `R` digits all
below `p / 2`. It has at most `((p + 1) / 2) ^ R` elements. -/
def H2 : Prop :=
  ∀ p R i : ℕ, p.Prime →
    ((range (p ^ (R + 1))).filter fun c =>
        c % p = i ∧ ∀ r ∈ Finset.range R, 2 * ((c / p ^ (r + 1)) % p) < p).card ≤ ((p + 1) / 2) ^ R

/-- The core: the step with the primes `B < p ≤ Y` removed from the condition, paid for by the
digit-sieve loss. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T Y : ℕ, ∃ R : ℕ → ℕ, ∃ G : Finset ℕ, G ⊆ range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) +
          (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
            (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → Y < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 2 ≤ j ∧
            2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j

/-- Kummer, converse direction: a prime dividing `C(2n, n)` has a carry at some scale `j ≥ 1`. -/
lemma exists_carry {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n.centralBinom) :
    ∃ j, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  have hpos : 0 < n.centralBinom.factorization p :=
    hp.factorization_pos_of_dvd (Nat.centralBinom_ne_zero n) hdvd
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [mem_filter, mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩

/-- A carry at the modulus `q` is a Legendre quotient jump at `q`. -/
lemma jump_of_carry {n q : ℕ} (hq : 0 < q) (h : q ≤ 2 * (n % q)) :
    2 * (n / q) < 2 * n / q := by
  have hdm := Nat.div_add_mod n q
  have h1 : (2 * (n / q) + 1) * q ≤ 2 * n := by
    have e : (2 * (n / q) + 1) * q = 2 * (q * (n / q)) + q := by ring
    rw [e]
    omega
  exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le hq).mpr h1)

/-- The lowest base-`p` digit of `n` is `i` when `p` divides `n - i` and `i < p`. -/
lemma mod_eq_of_dvd_sub {n p i : ℕ} (hin : i ≤ n) (hip : i < p) (hd : p ∣ n - i) :
    n % p = i := by
  have h : i % p = n % p := (Nat.modEq_iff_dvd' hin).mpr hd
  rw [← h]
  exact Nat.mod_eq_of_lt hip

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, hkB, hcore⟩ := h3 k
  refine ⟨B, hkB, fun M hM hsm => ?_⟩
  obtain ⟨T, Y, R, G, hGT, hsize, hgood⟩ := hcore M hM hsm
  have hone : ∀ i ∈ range (k + 1), ∀ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
      ((range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
    intro i hi p hp
    have hpP : p.Prime := (mem_filter.mp hp).2
    have hpB : B < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hi' : i < k + 1 := mem_range.mp hi
    have hpM : ¬ p ∣ M := fun hd => by
      have := hsm p hpP hd
      omega
    exact (h1 M T p (R p) i hpP hpM (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (h2 p (R p) i hpP))
  have hbad : ((range (k + 1)).biUnion fun i => ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p =>
      (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom).card ≤
      (k + 1) * ∑ p ∈ (Finset.Ioc B Y).filter Nat.Prime,
        (T / p ^ (R p + 1) + 1) * ((p + 1) / 2) ^ R p := by
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun i hi => card_biUnion_le.trans (sum_le_sum (hone i hi))).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  refine ⟨T, G \ ((range (k + 1)).biUnion fun i => ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p =>
      (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom),
    sdiff_subset.trans hGT, ?_, ?_⟩
  · have hsd := le_card_sdiff ((range (k + 1)).biUnion fun i =>
      ((Finset.Ioc B Y).filter Nat.Prime).biUnion fun p => (range T).filter fun t =>
        p ∣ M * (t + 1) - 1 - i ∧ ¬ p ∣ (M * (t + 1) - 1).centralBinom) G
    omega
  · intro t ht p hp hBp i hik hd
    obtain ⟨htG, htbad⟩ := mem_sdiff.mp ht
    by_cases hY : Y < p
    · exact hgood t htG p hp hBp hY i hik hd
    · have hcb : p ∣ (M * (t + 1) - 1).centralBinom := by
        by_contra hnd
        apply htbad
        refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨p, ?_, ?_⟩⟩
        · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, by omega⟩, hp⟩
        · exact mem_filter.mpr ⟨hGT htG, hd, hnd⟩
      obtain ⟨j, hj1, hcarry⟩ := exists_carry hp hcb
      have hn : i ≤ M * (t + 1) - 1 := by
        have hle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
        omega
      have hmod : (M * (t + 1) - 1) % p = i := mod_eq_of_dvd_sub hn (by omega) hd
      refine ⟨j, ?_, jump_of_carry (pow_pos hp.pos j) hcarry⟩
      by_contra hj2
      have hj : j = 1 := by omega
      subst hj
      rw [pow_one, hmod] at hcarry
      omega

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41

