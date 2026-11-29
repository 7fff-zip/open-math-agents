import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H1.R1.H1
-- Credit: @joffewilliam

/-!
# Quadratic Residue Obstructions (-1 and -2) and Graham 3-Adic Splitting for Binary-Seed Primes

Reduces `Erdos1052.erdos_1052.R4.H1.R1.H1` (uniform bound on simple odd primes `p ∥ n` dividing
the binary seed `1 + 2 ^ v_2(n)` of a unitary perfect number `n`) by proving unconditionally:

1. **Graham 3-adic bound for `p ≡ 2 (mod 3)`**: every simple odd prime `p ∥ n` with `p % 3 = 2`
   satisfies `3 ∣ 1 + p`, contributing at least `1` to `n.factorization 3` via
   `OMA.R_Erdos1052_erdos_1052_R4.balance_eq`. Hence all such primes dividing `1 + 2 ^ v_2(n)` are
   unconditionally bounded in count by `n.factorization 3`.
2. **Even-`a` quadratic residue obstruction (`-1` is a square mod `p`)**: when `Even (n.factorization 2)`
   (`a = 2k`), `p ∣ 1 + 2 ^ (2k)` gives `(2 ^ k : ZMod p) ^ 2 = -1`, forcing `p % 4 = 1` by
   `ZMod.exists_sq_eq_neg_one_iff`. Combining with `p % 3 = 1` eliminates every residue class mod 12
   except `p % 12 = 1`, forcing `13 ≤ p` and exact 2-adic valuation `(1 + p).factorization 2 = 1`.
3. **Odd-`a` quadratic residue obstruction (`-2` is a square mod `p`)**: when `Odd (n.factorization 2)`
   (`a = 2k + 1`), `p ∣ 1 + 2 ^ (2k + 1)` gives `(2 ^ (k + 1) : ZMod p) ^ 2 = -2`, forcing
   `legendreSym p (-2) = 1` and hence `p % 8 = 1 ∨ p % 8 = 3` by `jacobiSym.at_neg_two`. Combining
   with `p % 3 = 1` eliminates every residue class mod 24 except `p % 24 = 1` or `p % 24 = 19`
   (forcing `19 ≤ p`).

This splits `Erdos1052.erdos_1052.R4.H1.R1.H1` cleanly into three disjoint arithmetic hypotheses:
- `H1`: uniform bound on `n.factorization 3` (paying for all `p ≡ 2 (mod 3)` seed primes);
- `H2`: uniform bound on even-`a` simple seed primes `p ≡ 1 (mod 12)` (`13 ≤ p`, `v_2(1 + p) = 1`);
- `H3`: uniform bound on odd-`a` simple seed primes `p ≡ 1, 19 (mod 24)` (`19 ≤ p`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on the 3-adic valuation of a unitary perfect number (which unconditionally bounds
all simple odd primes `p ≡ 2 (mod 3)` dividing `1 + 2 ^ v_2(n)`). -/
def H1 : Prop :=
  ∃ E₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.factorization 3 ≤ E₃

/-- Uniform bound on simple odd primes `p ≡ 1 (mod 12)` dividing `1 + 2 ^ v_2(n)` when `v_2(n)` is
even (`2 ≤ v_2(n)`, `13 ≤ p`, `(1 + p).factorization 2 = 1`). -/
def H2 : Prop :=
  ∃ Cₑ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    (n.primeFactors.filter
      (fun p => p % 12 = 1 ∧ 13 ≤ p ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)).card ≤ Cₑ

/-- Uniform bound on simple odd primes `p ≡ 1, 19 (mod 24)` dividing `1 + 2 ^ v_2(n)` when `v_2(n)`
is odd (`19 ≤ p`). -/
def H3 : Prop :=
  ∃ Cₒ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    Odd (n.factorization 2) →
    (n.primeFactors.filter
      (fun p => (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
        p ∣ 1 + 2 ^ n.factorization 2)).card ≤ Cₒ

lemma mod_four_eq_one_of_dvd_one_add_two_pow_even {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Even a) (hdvd : p ∣ 1 + 2 ^ a) : p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have hz : ((1 + 2 ^ (k + k) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + 2 ^ (k + k)) p).mpr hdvd
  have hsq : (-1 : ZMod p) = (2 : ZMod p) ^ k * (2 : ZMod p) ^ k := by
    have h1 : (1 : ZMod p) + (2 : ZMod p) ^ k * (2 : ZMod p) ^ k = 0 := by
      push_cast at hz
      rw [pow_add] at hz
      exact hz
    linear_combination -h1
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp ⟨(2 : ZMod p) ^ k, hsq⟩
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  omega

lemma mod_eight_of_dvd_one_add_two_pow_odd {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : Odd a) (hdvd : p ∣ 1 + 2 ^ a) : p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have hz : ((1 + 2 ^ (2 * k + 1) : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (1 + 2 ^ (2 * k + 1)) p).mpr hdvd
  have hsq : IsSquare ((-2 : ℤ) : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    push_cast at hz ⊢
    have hpow : (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) =
        2 * (2 : ZMod p) ^ (2 * k + 1) := by
      rw [← pow_add, show (k + 1) + (k + 1) = (2 * k + 1) + 1 by omega, pow_succ']
    rw [hpow]
    linear_combination -2 * hz
  have hnz : ((-2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast at h0 ⊢
      linear_combination -h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
  have hleg : legendreSym p (-2 : ℤ) = 1 := (legendreSym.eq_one_iff p hnz).mpr hsq
  have ho : Odd p := hp.odd_of_ne_two hp2
  have hmod2 : p % 2 ≠ 0 := by
    have := Nat.odd_iff.mp ho
    omega
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.at_neg_two ho,
    ZMod.χ₈'_nat_eq_if_mod_eight] at hleg
  have hcases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
    have := Nat.odd_iff.mp ho
    omega
  rcases hcases with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp [h, hmod2] at hleg
  · simp [h, hmod2] at hleg

lemma v2_one_add_eq_one_of_mod4_one {p : ℕ} (hp : p % 4 = 1) :
    (1 + p).factorization 2 = 1 := by
  have h2 : 2 ^ 1 ∣ 1 + p := by omega
  have h4 : ¬ 2 ^ 2 ∣ 1 + p := by omega
  have hge : 1 ≤ (1 + p).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2
  have hlt : (1 + p).factorization 2 < 2 := by
    by_contra hle
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr (by omega))
  omega

lemma three_adic_simple_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 := by
  set T := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)
  have hprod := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 3) hprod
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at hfac
  calc
    T.card = ∑ _p ∈ T, 1 := by simp
    _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 3 := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨_, he1, hmod⟩ := Finset.mem_filter.mp hp
      rw [he1, pow_one]
      exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp (by omega)
    _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = n.factorization 3 := hfac

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H1 := by
  rintro ⟨E3, hE3⟩ ⟨Ce, hCe⟩ ⟨Co, hCo⟩
  refine ⟨1 + E3 + max Ce Co, fun n hn ha1 => ?_⟩
  set S := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)
  set T3 := n.primeFactors.filter (fun p => n.factorization p = 1 ∧ p % 3 = 2)
  have hT3 : T3.card ≤ E3 := (three_adic_simple_bound hn).trans (hE3 n hn)
  by_cases ha_ev : Even (n.factorization 2)
  · have ha2 : 2 ≤ n.factorization 2 := by
      obtain ⟨k, hk⟩ := ha_ev
      omega
    set Se := n.primeFactors.filter
      (fun p => p % 12 = 1 ∧ 13 ≤ p ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)
    have hsub : S ⊆ ({3} : Finset ℕ) ∪ T3 ∪ Se := by
      intro p hp
      obtain ⟨hpm, hp2, he1, hdvd⟩ := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpge2 := hpp.two_le
      simp only [Finset.mem_union, Finset.mem_singleton]
      by_cases hp3 : p = 3
      · left; left; exact hp3
      · have hmod3_ne0 : p % 3 ≠ 0 := by
          intro h0
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        by_cases hmod3_2 : p % 3 = 2
        · left; right
          exact Finset.mem_filter.mpr ⟨hpm, he1, hmod3_2⟩
        · right
          have hmod4 : p % 4 = 1 := mod_four_eq_one_of_dvd_one_add_two_pow_even hpp hp2 ha_ev hdvd
          have hmod12 : p % 12 = 1 := by omega
          have hp13 : 13 ≤ p := by omega
          exact Finset.mem_filter.mpr
            ⟨hpm, hmod12, hp13, he1, v2_one_add_eq_one_of_mod4_one hmod4, hdvd⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3) Se
    have hc3 := Finset.card_union_le ({3} : Finset ℕ) T3
    rw [Finset.card_singleton] at hc3
    have hSe : Se.card ≤ Ce := hCe n hn ha2 ha_ev
    have hmax : Ce ≤ max Ce Co := le_max_left Ce Co
    omega
  · have ha_odd : Odd (n.factorization 2) := Nat.not_even_iff_odd.mp ha_ev
    set So := n.primeFactors.filter
      (fun p => (p % 24 = 1 ∨ p % 24 = 19) ∧ 19 ≤ p ∧ n.factorization p = 1 ∧
        p ∣ 1 + 2 ^ n.factorization 2)
    have hsub : S ⊆ ({3} : Finset ℕ) ∪ T3 ∪ So := by
      intro p hp
      obtain ⟨hpm, hp2, he1, hdvd⟩ := Finset.mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpm
      have hpge2 := hpp.two_le
      simp only [Finset.mem_union, Finset.mem_singleton]
      by_cases hp3 : p = 3
      · left; left; exact hp3
      · have hmod3_ne0 : p % 3 ≠ 0 := by
          intro h0
          exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        by_cases hmod3_2 : p % 3 = 2
        · left; right
          exact Finset.mem_filter.mpr ⟨hpm, he1, hmod3_2⟩
        · right
          have hmod8 := mod_eight_of_dvd_one_add_two_pow_odd hpp hp2 ha_odd hdvd
          have hmod24 : p % 24 = 1 ∨ p % 24 = 19 := by omega
          have hp19 : 19 ≤ p := by omega
          exact Finset.mem_filter.mpr ⟨hpm, hmod24, hp19, he1, hdvd⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (({3} : Finset ℕ) ∪ T3) So
    have hc3 := Finset.card_union_le ({3} : Finset ℕ) T3
    rw [Finset.card_singleton] at hc3
    have hSo : So.card ≤ Co := hCo n hn ha_odd
    have hmax : Co ≤ max Ce Co := le_max_right Ce Co
    omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1
