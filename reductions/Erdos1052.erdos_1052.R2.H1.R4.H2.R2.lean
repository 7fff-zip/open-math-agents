import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4

/-! Reduce the odd-exponent core bound to prime factors of alternating cofactors. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

private lemma cofactor_dvd_twice {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (he : Odd (n.factorization q)) :
    (q ^ n.factorization q + 1) / (q + 1) ∣ 2 * n := by
  obtain ⟨hnpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hsum
  have hd : q + 1 ∣ q ^ n.factorization q + 1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow q 1
  apply (Nat.div_dvd_of_dvd hd).trans
  rw [add_comm, ← hsum]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

/-- Bound only the primes of the unitary perfect number that divide the
alternating cofactor and exceed twice the exponent. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 →
    let e := n.factorization q
    3 ≤ e → Odd e → ∀ r ∈ n.primeFactors, 2 * e < r →
      r ∣ (q ^ e + 1) / (q + 1) → r ≤ P

/-- A primitive divisor at index 2e in the Bang–Zsigmondy theorem gives
such a prime. Its order excludes it from the denominator. -/
def H2 : Prop :=
  ∀ q e : ℕ, 3 ≤ q → 3 ≤ e → Odd e →
    ∃ r : ℕ, r.Prime ∧ 2 * e < r ∧ r ∣ (q ^ e + 1) / (q + 1)

/-- For fixed odd e at least three, the quotient is the value of an
integer polynomial with at least two distinct roots. The greatest prime
factor theorem for polynomial values therefore bounds its smooth inputs. -/
def H3 : Prop :=
  ∀ P e : ℕ, ∃ Q : ℕ, ∀ q : ℕ, 3 ≤ e → Odd e → 3 ≤ q →
    (∀ r : ℕ, r.Prime → r ∣ (q ^ e + 1) / (q + 1) → r ≤ P) → q ≤ Q

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4.H2 := by
  classical
  rintro ⟨P, hP⟩ hlarge hfixed
  choose Q hQ using hfixed P
  let M := (Finset.range (P + 1)).sup Q + 1
  refine ⟨(M ^ P) ^ (M + 1), ?_⟩
  intro n hn
  dsimp only
  intro hS _ _ _ _
  let R := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  change (∏ q ∈ R, q ^ n.factorization q) ≤ _
  have hbounds (q : ℕ) (hq : q ∈ R) : q ≤ M ∧ n.factorization q ≤ P := by
    obtain ⟨hqmem, hqne, hemin, hodd⟩ := Finset.mem_filter.mp hq
    let e := n.factorization q
    have hqmin := (Nat.prime_of_mem_primeFactors hqmem).two_le
    have hq3 : 3 ≤ q := by omega
    have he3 : 3 ≤ e := by
      obtain ⟨k, hk⟩ := hodd
      dsimp [e]
      omega
    have hdiv := cofactor_dvd_twice hn hqmem hodd
    have hbig (r : ℕ) (hr : r.Prime) (hlt : 2 * e < r)
        (hd : r ∣ (q ^ e + 1) / (q + 1)) : r ≤ P := by
      have hrn : r ∣ n := (hr.dvd_mul.mp (hd.trans hdiv)).resolve_left
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
      exact hP n hn hS q hqmem hqne he3 hodd r
        (Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩) hlt hd
    obtain ⟨r, hr, hlt, hd⟩ := hlarge q e hq3 he3 hodd
    have hrP := hbig r hr hlt hd
    have heP : e ≤ P := by omega
    have hbase := hQ e q he3 hodd hq3 (fun s hs hsdiv => by
      by_cases h : 2 * e < s
      · exact hbig s hs h hsdiv
      · omega)
    have hsup : Q e ≤ (Finset.range (P + 1)).sup Q :=
      Finset.le_sup (f := Q) (Finset.mem_range.mpr (by omega))
    exact ⟨hbase.trans (hsup.trans (Nat.le_succ _)), heP⟩
  have hsub : R ⊆ Finset.range (M + 1) :=
    fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hbounds q hq).1)
  have hcard : R.card ≤ M + 1 := by simpa using Finset.card_le_card hsub
  have hM : 0 < M := Nat.succ_pos _
  calc
    (∏ q ∈ R, q ^ n.factorization q) ≤ ∏ _q ∈ R, M ^ P := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      obtain ⟨hbase, hexp⟩ := hbounds q hq
      exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hM hexp)
    _ = (M ^ P) ^ R.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos hM _) hcard

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2
