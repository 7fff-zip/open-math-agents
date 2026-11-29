import OMAStatements.S_oeis_a058953

/-!
At the listed term `41 * 2^24`, the divisor count is 50 and A058933 is 49,
although 15 is a cube modulo 41. To compute the latter count, note that any
number with 25 prime factors in this range must be divisible by `2^18`:
eight factors at least 3 would already give `3^8 * 2^17 > 41 * 2^24`.
After dividing out the common power of two, only numbers up to 2624 remain.
-/

namespace A058953Proof

open OMA.S_oeis_a058953 ArithmeticFunction

private theorem odd_factor_bound {n : ℕ} (hn : 0 < n) (hodd : ¬ 2 ∣ n) :
    3 ^ n.primeFactorsList.length ≤ n := by
  have bound (l : List ℕ) (h : ∀ p ∈ l, 3 ≤ p) : 3 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons p l ih =>
      have hp := h p (by simp)
      have hl := ih (fun q hq => h q (by simp [hq]))
      simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul hp hl
  calc
    _ ≤ n.primeFactorsList.prod := bound _ (by
      intro p hp
      have hlo := (Nat.prime_of_mem_primeFactorsList hp).two_le
      have hne : p ≠ 2 := by
        rintro rfl
        exact hodd (Nat.dvd_of_mem_primeFactorsList hp)
      omega)
    _ = n := Nat.prod_primeFactorsList hn.ne'

private theorem growth (e : ℕ) : 2624 * 2 ^ (e + 1) < 3 ^ (7 + (e + 1)) := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [show 7 + (e + 1 + 1) = (7 + (e + 1)) + 1 by omega, pow_succ (3 : ℕ),
      pow_succ (2 : ℕ) (e + 1)]
    omega

private theorem strip_twos (e n : ℕ) (hpos : 0 < n)
    (hbound : n ≤ 2624 * 2 ^ e) (hlen : cardFactors n = 7 + e) :
    ∃ t, 0 < t ∧ t ≤ 2624 ∧ cardFactors t = 7 ∧ n = 2 ^ e * t := by
  induction e generalizing n with
  | zero => exact ⟨n, hpos, by simpa using hbound, by simpa using hlen, by simp⟩
  | succ e ih =>
    have evenN : 2 ∣ n := by
      by_contra hn
      have hlo := odd_factor_bound hpos hn
      change n.primeFactorsList.length = 7 + (e + 1) at hlen
      rw [hlen] at hlo
      exact (not_lt_of_ge (hlo.trans hbound)) (growth e)
    obtain ⟨m, rfl⟩ := evenN
    have hm : 0 < m := by omega
    rw [cardFactors_mul (by decide) hm.ne', cardFactors_apply_prime Nat.prime_two] at hlen
    rw [pow_succ] at hbound
    obtain ⟨t, ht, htmax, htlen, hmt⟩ := ih m hm (by omega) (by omega)
    exact ⟨t, ht, htmax, htlen, by rw [hmt, pow_succ]; ring⟩

private abbrev small := (Finset.Icc 1 2624).filter (fun t => t.primeFactorsList.length = 7)

private theorem count : a058933 (41 * 2 ^ 24) = 49 := by
  have len : (41 * 2 ^ 24 : ℕ).primeFactorsList.length = 25 := by
    change cardFactors (41 * 2 ^ 24) = 25
    rw [cardFactors_mul (by decide) (by decide), cardFactors_apply_prime (by decide : Nat.Prime 41),
      cardFactors_apply_prime_pow Nat.prime_two]
  unfold a058933
  rw [len]
  let scale : ℕ ↪ ℕ := ⟨fun t => 2 ^ 18 * t, fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) h⟩
  have representation :
      ((Finset.Icc 1 (41 * 2 ^ 24)).filter (fun t => t.primeFactorsList.length = 25)) =
        small.map scale := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map]
    constructor
    · rintro ⟨⟨hn, hupper⟩, hlen⟩
      obtain ⟨t, ht, htmax, htlen, hnt⟩ :=
        strip_twos 18 n hn (by exact hupper) (by exact hlen)
      exact ⟨t, ⟨⟨ht, htmax⟩, htlen⟩, hnt.symm⟩
    · rintro ⟨t, ⟨⟨ht, htmax⟩, htlen⟩, rfl⟩
      change (1 ≤ 262144 * t ∧ 262144 * t ≤ 687865856) ∧ cardFactors (2 ^ 18 * t) = 25
      refine ⟨by omega, ?_⟩
      rw [cardFactors_mul (by decide) (by omega), cardFactors_apply_prime_pow Nat.prime_two]
      change cardFactors t = 7 at htlen
      omega
  rw [representation, Finset.card_map]
  set_option maxRecDepth 32768 in
    decide +kernel

private theorem divisors : (41 * 2 ^ 24 : ℕ).divisors.card = 50 := by
  have hc : Nat.Coprime 41 (2 ^ 24) := (by decide : Nat.Coprime 41 2).pow_right _
  rw [hc.card_divisors_mul, Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]
  decide

theorem refute : ¬ (type_of% @OMA.S_oeis_a058953.main) := by
  intro h
  have hm := (h 41 24 1 (by decide) (by decide) (by rw [divisors, count])).2 (by decide)
  have hzero := hm.mpr ⟨7, by decide⟩
  contradiction

end A058953Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a058953.main) :=
  A058953Proof.refute
