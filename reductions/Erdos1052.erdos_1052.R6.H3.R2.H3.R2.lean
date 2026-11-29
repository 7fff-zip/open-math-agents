import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2

-- Reduction Erdos1052.erdos_1052.R6.H3.R2.H3.R2 of step Erdos1052.erdos_1052.R6.H3.R2.H3
-- Credit: @bennybuoy

/-!
# Splitting the `¬ 5 ∣ n` Frei family by the 2-adic valuation of `a = v₂(n)`

Write `a = padicValNat 2 n` (so `4 ∣ a`). If `2 ^ j` exactly divides `a`, then the Fermat number
`F_j = 2 ^ (2 ^ j) + 1` divides `2 ^ a + 1`, which divides `n`. We prove:

* if `a % 8 = 4` then `17 ∣ n`, and since `17 ≡ 2 (mod 3)`, the exponent of `17` in `n` is even
  and positive, so `17 ^ 2 ∣ n`;
* if `a % 16 = 8` then `257 ∣ n`, and since `257 ≡ 2 (mod 3)`, likewise `257 ^ 2 ∣ n` with even
  exponent.

Pieces:
* `H1`: uniform bound on `a` in the family when `a % 8 = 4` (forced square of the Fermat prime 17).
* `H2`: uniform bound on `a` in the family when `a % 16 = 8` (forced square of the Fermat prime 257).
* `H3`: uniform bound on `a` in the family when `16 ∣ a`, with the repeated prime `q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2

open OMA.R_Erdos1052_erdos_1052_R6_H3_R2

/-- Frei family, `¬ 5 ∣ n`, `a ≡ 4 (mod 8)`: then `17 ^ 2 ∣ n` with even exponent. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n % 8 = 4 →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n → 17 ^ 2 ∣ n → Even (n.factorization 17) →
    padicValNat 2 n ≤ A

/-- Frei family, `¬ 5 ∣ n`, `a ≡ 8 (mod 16)`: then `257 ^ 2 ∣ n` with even exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → padicValNat 2 n % 16 = 8 →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n → 257 ^ 2 ∣ n → Even (n.factorization 257) →
    padicValNat 2 n ≤ A

/-- Frei family, `¬ 5 ∣ n`, `16 ∣ a`, with the forced repeated prime `q`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 16 ∣ padicValNat 2 n →
    50 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    ¬ 5 ∣ n →
    (∃ q : ℕ, q.Prime ∧ 17 ≤ q ∧ q % 12 = 5 ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧
      q ^ 2 ∣ n ∧ Even (n.factorization q)) →
    padicValNat 2 n ≤ A

/-- If `a = m * (2 * k + 1)` then `2 ^ m + 1 ∣ 2 ^ a + 1`. -/
lemma fermat_dvd {a m : ℕ} (k : ℕ) (ha : a = m * (2 * k + 1)) :
    2 ^ m + 1 ∣ 2 ^ a + 1 := by
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have h := hodd.nat_add_dvd_pow_add_pow (2 ^ m) 1
  rw [one_pow, ← pow_mul, ← ha] at h
  exact h

/-- A prime `r ≡ 2 (mod 3)` dividing `n` in the Frei family occurs to an even exponent `≥ 2`. -/
lemma sq_dvd_of_mod3 {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime)
    (hr3 : r % 3 = 2) (hr2 : r ≠ 2)
    (hmod : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1)
    (hrn : r ∣ n) : r ^ 2 ∣ n ∧ Even (n.factorization r) := by
  have hrmem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn.2.ne'⟩
  have hev : Even (n.factorization r) := even_exp_of_mod3_eq_two hr3 (hmod r hrmem hr2)
  have hpos : 0 < n.factorization r := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hge2 : 2 ≤ n.factorization r := by
    obtain ⟨t, ht⟩ := hev
    omega
  exact ⟨(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2, hev⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2.H3 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn h4 h50 hmod hn5 hq
  have hdvdn := two_pow_add_one_dvd hn (by omega)
  have hcase : padicValNat 2 n % 8 = 4 ∨ padicValNat 2 n % 16 = 8 ∨ 16 ∣ padicValNat 2 n := by
    omega
  rcases hcase with h | h | h
  · have h17 : 17 ∣ n := by
      have : 2 ^ 4 + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
        fermat_dvd (padicValNat 2 n / 8) (by omega)
      exact this.trans hdvdn
    obtain ⟨hsq, hev⟩ := sq_dvd_of_mod3 hn (by norm_num) (by norm_num) (by norm_num) hmod h17
    exact (hA1 n hn h h50 hmod hn5 hsq hev).trans (le_max_left _ _)
  · have h257 : 257 ∣ n := by
      have : 2 ^ 8 + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
        fermat_dvd (padicValNat 2 n / 16) (by omega)
      exact this.trans hdvdn
    obtain ⟨hsq, hev⟩ := sq_dvd_of_mod3 hn (by norm_num) (by norm_num) (by norm_num) hmod h257
    exact (hA2 n hn h h50 hmod hn5 hsq hev).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hA3 n hn h h50 hmod hn5 hq).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R2
