import FormalConjectures.ErdosProblems.«396»

/-!
# Erdős 396: Legendre odd-quotient bands and the `√(2 n)` large-prime threshold

For a prime `p`, Legendre's formula expresses `v_p(C(2 n, n))` as the number of scales `j ≥ 1`
for which the quotient `⌊2 n / p ^ j⌋` is odd (`2 n / p ^ j = 2 q + 1`, equivalently
`p ^ j ∈ (n / (q + 1), 2 n / (2 q + 1)]`).

Unconditionally proved below:
1. Large-prime automatic squarefreeness (`large_prime_val_le_one`):
   for every prime `p > k` with `Nat.sqrt (2 * n) < p` (and `k < n`), `p ^ 2` cannot divide any
   factor `n - i` (`i ≤ k`), and `p` divides at most one factor `n - i`, so
   `(n.descFactorial (k + 1)).factorization p ≤ 1`. Consequently, a single odd-quotient condition
   `Odd ((2 * n) / p)` suffices to guarantee `v_p(n.descFactorial (k + 1)) ≤ v_p(C(2 n, n))`.
2. Medium-prime single-factor isolation (`gt_k_val_eq_single`):
   every prime `p > k` dividing `n.descFactorial (k + 1)` divides a unique factor `n - i` (`i ≤ k`),
   so `(n.descFactorial (k + 1)).factorization p = (n - i).factorization p`.
3. Small-prime factorial absorption (`small_primes_absorbed`):
   if `((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1` and `k + 1 ≤ n`, then every prime `p ≤ k + 1`
   satisfies `(n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p`.

This splits `Erdos396.erdos_396` into:
- `H1` (Legendre odd-quotient band criterion): for every prime `p`, `n`, and `b` with `2 * n < p ^ b`,
  `((Finset.Ico 1 b).filter (fun j => Odd ((2 * n) / p ^ j))).card ≤ n.centralBinom.factorization p`.
- `H2` (core, free of `centralBinom` and `descFactorial` for all `p > k + 1`): for every `k`,
  existence of `n > k + 1` with `((k + 1)!)^((k + 1)^2) ∣ n + 1` such that:
  - every medium prime `k + 1 < p ≤ Nat.sqrt (2 * n)` dividing `n - i` (`i ≤ k`) has at least
    `(n - i).factorization p` scales `j ∈ Ico 1 (Nat.log p (2 * n) + 1)` with `Odd ((2 * n) / p ^ j)`,
  - every large prime `Nat.sqrt (2 * n) < p` (and `k + 1 < p`) dividing some `n - i` (`i ≤ k`)
    lies in an odd-quotient band `Odd ((2 * n) / p)`.
-/

namespace OMA.R_Erdos396_erdos_396_R11

/-- Legendre odd-quotient band criterion: `v_p(C(2n, n))` is at least the number of scales
`j ∈ [1, b)` with `Odd ((2 * n) / p ^ j)`. -/
def H1 : Prop :=
  ∀ n p b : ℕ, p.Prime → 2 * n < p ^ b →
    ((Finset.Ico 1 b).filter (fun j => Odd ((2 * n) / p ^ j))).card ≤
      n.centralBinom.factorization p

/-- Core: existence of `n` in the progression `((k + 1)!)^((k + 1)^2) ∣ n + 1` where every medium
prime `k + 1 < p ≤ √(2n)` dividing `n - i` has enough odd-quotient scales and every large prime
`√(2n) < p` dividing `n - i` lies in an odd-quotient band `Odd ((2 * n) / p)`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k + 1 < n ∧
    ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1 ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ Nat.sqrt (2 * n) →
      ∀ i ≤ k, p ∣ n - i →
        (n - i).factorization p ≤
          ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
            (fun j => Odd ((2 * n) / p ^ j))).card) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → Nat.sqrt (2 * n) < p →
      ∀ i ≤ k, p ∣ n - i → Odd ((2 * n) / p))

/-- If `p ^ (k + 1) ∣ n + 1`, then each factor `n - m` (`m ≤ k`) has `p`-adic valuation `≤ k`. -/
lemma val_le_of_pow_dvd_succ {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k + 1) ∣ n + 1) :
    ∀ m ≤ k, m ≤ n → (n - m).factorization p ≤ k := by
  intro m hm hmn
  have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le _
  by_contra h
  have h' : k + 1 ≤ (n - m).factorization p := by omega
  have hpos : n - m ≠ 0 := by
    intro h0
    have hnm : n = m := by omega
    subst hnm
    have h1 : p ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hE
    omega
  have hd : p ^ (k + 1) ∣ n - m := (hp.pow_dvd_iff_le_factorization hpos).mpr h'
  have hsub : p ^ (k + 1) ∣ (n + 1) - (n - m) := Nat.dvd_sub hE hd
  have heq : (n + 1) - (n - m) = m + 1 := by omega
  rw [heq] at hsub
  have h1 : p ^ (k + 1) ≤ m + 1 := Nat.le_of_dvd (by omega) hsub
  omega

/-- Summing over factors: if `p ^ (k + 1) ∣ n + 1` and `k + 1 ≤ n`, then
`v_p(n.descFactorial m) ≤ m * k` for `m ≤ k + 1`. -/
lemma descFactorial_val_le {p k n : ℕ} (hp : p.Prime) (hE : p ^ (k + 1) ∣ n + 1)
    (hkn : k + 1 ≤ n) : ∀ m ≤ k + 1, (n.descFactorial m).factorization p ≤ m * k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hne1 : n - m ≠ 0 := by omega
    have hne2 : n.descFactorial m ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ, Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
    have h1 := val_le_of_pow_dvd_succ hp hE m (by omega) (by omega)
    have h2 := ih (by omega)
    nlinarith

/-- Small-prime factorial absorption: if `((k + 1)!)^((k + 1)^2) ∣ n + 1` and `k + 1 ≤ n`, then
every prime `p ≤ k + 1` satisfies `v_p(n.descFactorial (k + 1)) ≤ v_p(C(2n, n))`. -/
theorem small_primes_absorbed {k n p : ℕ} (hp : p.Prime) (hpk : p ≤ k + 1) (hkn : k + 1 ≤ n)
    (hdiv : ((k + 1).factorial) ^ ((k + 1) ^ 2) ∣ n + 1) :
    (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p := by
  have hpF : p ∣ (k + 1).factorial := (Nat.Prime.dvd_factorial hp).mpr hpk
  have hpE : p ^ ((k + 1) ^ 2) ∣ n + 1 := (pow_dvd_pow_of_dvd hpF _).trans hdiv
  have hcb : (k + 1) ^ 2 ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (hpE.trans (Nat.succ_dvd_centralBinom n))
  have hE : p ^ (k + 1) ∣ n + 1 := (pow_dvd_pow p (by nlinarith)).trans hpE
  have hd := descFactorial_val_le hp hE hkn (k + 1) le_rfl
  nlinarith

/-- A prime dividing `n.descFactorial (k + 1)` divides some factor `n - i` (`i ≤ k`). -/
lemma exists_shift_dvd {n k p : ℕ} (hp : p.Prime) (hdvd : p ∣ n.descFactorial (k + 1)) :
    ∃ i ≤ k, p ∣ n - i := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_⟩
    simpa [Nat.descFactorial] using hdvd
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨i, hi, hd⟩ := ih h
      exact ⟨i, by omega, hd⟩

/-- For any prime `p > k` dividing `n.descFactorial (k + 1)` (with `k < n`), there is a unique
factor `n - i` (`i ≤ k`) divisible by `p`, and `(n.descFactorial (k + 1)).factorization p = (n - i).factorization p`. -/
theorem gt_k_val_eq_single {n k p : ℕ} (hp : p.Prime) (hkn : k < n) (hkp : k < p)
    (hdvd : p ∣ n.descFactorial (k + 1)) :
    ∃ i ≤ k, p ∣ n - i ∧ (n.descFactorial (k + 1)).factorization p = (n - i).factorization p := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simpa [Nat.descFactorial] using hdvd
    · simp [Nat.descFactorial]
  | succ k ih =>
    have hne1 : n - (k + 1) ≠ 0 := by omega
    have hne2 : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    rw [Nat.descFactorial_succ] at hdvd ⊢
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply]
    by_cases hlast : p ∣ n - (k + 1)
    · have hprev : ¬ p ∣ n.descFactorial (k + 1) := by
        intro h
        obtain ⟨i, hi, hdiv⟩ := exists_shift_dvd hp h
        have heq : (n - i) - (n - (k + 1)) = k + 1 - i := by omega
        have hgap : p ∣ k + 1 - i := heq ▸ Nat.dvd_sub hdiv hlast
        have hle := Nat.le_of_dvd (by omega : 0 < k + 1 - i) hgap
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hprev, add_zero]
      exact ⟨k + 1, le_rfl, hlast, rfl⟩
    · have hprev : p ∣ n.descFactorial (k + 1) := (hp.dvd_mul.mp hdvd).resolve_left hlast
      obtain ⟨i, hi, hdiv, hval⟩ := ih (by omega) (by omega) hprev
      rw [Nat.factorization_eq_zero_of_not_dvd hlast, zero_add]
      exact ⟨i, by omega, hdiv, hval⟩

/-- Automatic squarefreeness above `√(2 n)`: any prime `p > Nat.sqrt (2 * n)` satisfies
`(n - i).factorization p ≤ 1` whenever `i < n`. -/
theorem large_prime_val_le_one {n i p : ℕ} (hp : p.Prime) (hin : i < n)
    (hbig : Nat.sqrt (2 * n) < p) :
    (n - i).factorization p ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ (n - i).factorization p := by omega
  have hne : n - i ≠ 0 := by omega
  have hp2 : p ^ 2 ∣ n - i := (hp.pow_dvd_iff_le_factorization hne).mpr hge2
  have hle : p ^ 2 ≤ n - i := Nat.le_of_dvd (by omega) hp2
  have hsq : 2 * n < p * p :=
    (Nat.lt_succ_sqrt (2 * n)).trans_le (Nat.mul_le_mul hbig hbig)
  have hpow : p ^ 2 = p * p := sq p
  omega

theorem main : H1 → H2 → type_of% @Erdos396.erdos_396 := by
  intro h1 h2 k
  obtain ⟨n, hkn, hdiv, hmed, hlarge⟩ := h2 k
  have hn0 : n.descFactorial (k + 1) ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  refine ⟨n, (Nat.factorization_le_iff_dvd hn0 (Nat.centralBinom_pos n).ne').mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ≤ k + 1
    · exact small_primes_absorbed hp hpk (by omega) hdiv
    · by_cases hpd : p ∣ n.descFactorial (k + 1)
      · obtain ⟨i, hik, hpni, hval⟩ := gt_k_val_eq_single hp (by omega) (by omega) hpd
        rw [hval]
        by_cases hsq : p ≤ Nat.sqrt (2 * n)
        · have hloglt : 2 * n < p ^ (Nat.log p (2 * n) + 1) :=
            Nat.lt_pow_succ_log_self hp.one_lt (2 * n)
          exact (hmed p hp (by omega) hsq i hik hpni).trans (h1 n p _ hp hloglt)
        · have hbig : Nat.sqrt (2 * n) < p := not_le.mp hsq
          have hle1 : (n - i).factorization p ≤ 1 := large_prime_val_le_one hp (by omega) hbig
          have hodd : Odd ((2 * n) / p) := hlarge p hp (by omega) hbig i hik hpni
          have h2n_lt : 2 * n < p ^ 2 := by
            have := (Nat.lt_succ_sqrt (2 * n)).trans_le (Nat.mul_le_mul hbig hbig)
            simpa only [sq] using this
          have h1mem : 1 ∈ (Finset.Ico 1 2).filter (fun j => Odd ((2 * n) / p ^ j)) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by norm_num⟩, ?_⟩
            simpa only [pow_one] using hodd
          have hcard1 : 1 ≤ ((Finset.Ico 1 2).filter (fun j => Odd ((2 * n) / p ^ j))).card :=
            Finset.card_pos.mpr ⟨1, h1mem⟩
          exact hle1.trans (hcard1.trans (h1 n p 2 hp h2n_lt))
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R11
