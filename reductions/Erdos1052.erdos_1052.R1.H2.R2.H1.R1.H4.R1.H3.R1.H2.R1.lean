import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1_H3_R1

/-! # 3-adic valuation of `1 + 2 ^ v_2(n)` and 4-adic split of `v_3(n)` for `H3.R1.H2`

Absorbing `padicValNat 2 n ≤ 9` via `A ≥ 9` upgrades the floor to `11 ≤ padicValNat 2 n`.
We split across `(3 ∣ padicValNat 2 n` vs `¬ 3 ∣ padicValNat 2 n)` and
`(n.factorization 3 % 4 = 2` vs `4 ∣ n.factorization 3)`:
* When `3 ∣ padicValNat 2 n` (`padicValNat 2 n % 6 = 3`): `15 ≤ padicValNat 2 n` and
  `9 ∣ 2 ^ padicValNat 2 n + 1`.
* When `¬ 3 ∣ padicValNat 2 n`: `(1 + 2 ^ padicValNat 2 n) % 9 ∈ {3, 6}`, so `1 + 2 ^ a`
  carries at most one factor of `3`, forcing `3` (or `27` when `4 ∣ n.factorization 3`) to
  divide `(∏ r ∈ R.erase 3, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))`.
* When `n.factorization 3 % 4 = 2`: `5 ∣ 1 + 3 ^ n.factorization 3 ∣ 2 * n`, forcing `5 ∣ n`
  and `5 ∈ n.primeFactors`.
* When `4 ∣ n.factorization 3`: `4 ≤ n.factorization 3` and `81 ∣ n`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R1.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R1.H3.R1.H2
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 15 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 3 →
    9 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → n.factorization 3 % 4 = 2 → 2 ≤ n.factorization 3 →
    5 ∣ n → 5 ∈ n.primeFactors →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R → 3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 15 ≤ padicValNat 2 n → padicValNat 2 n % 6 = 3 →
    9 ∣ 2 ^ padicValNat 2 n + 1 →
    81 ∣ n → 4 ∣ n.factorization 3 → 4 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R → 3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 11 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n →
    ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → n.factorization 3 % 4 = 2 → 2 ≤ n.factorization 3 →
    5 ∣ n → 5 ∈ n.primeFactors →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R → 3 ∈ n.primeFactors →
    3 ∣ (∏ r ∈ R.erase 3, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 11 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n →
    ¬ 9 ∣ 2 ^ padicValNat 2 n + 1 →
    81 ∣ n → 4 ∣ n.factorization 3 → 4 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R → 3 ∈ n.primeFactors →
    27 ∣ (∏ r ∈ R.erase 3, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A

lemma pow_six_mod_nine (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 6 by omega, pow_add, Nat.mul_mod, ih]
    decide

lemma two_pow_not_three_dvd_unit {a : ℕ} (hOdd : Odd a) (hnd3 : ¬ 3 ∣ a) :
    ¬ 9 ∣ 2 ^ a + 1 ∧ ∃ u : ℕ, 1 + 2 ^ a = 3 * u ∧ Nat.Coprime 3 u := by
  obtain ⟨m, hm⟩ := hOdd
  have hmod6 : a % 6 = 1 ∨ a % 6 = 5 := by omega
  have hdiv6 := Nat.div_add_mod a 6
  have h6 : 2 ^ (6 * (a / 6)) % 9 = 1 := pow_six_mod_nine (a / 6)
  have hrem9 : (1 + 2 ^ a) % 9 = 3 ∨ (1 + 2 ^ a) % 9 = 6 := by
    rcases hmod6 with h1 | h5
    · left
      have ha : a = 6 * (a / 6) + 1 := by omega
      rw [ha, pow_add, Nat.add_mod, Nat.mul_mod, h6]
      decide
    · right
      have ha : a = 6 * (a / 6) + 5 := by omega
      rw [ha, pow_add, Nat.add_mod, Nat.mul_mod, h6]
      decide
  refine ⟨?_, ?_⟩
  · intro h9
    have h0 : (1 + 2 ^ a) % 9 = 0 := by
      rw [add_comm]
      exact Nat.mod_eq_zero_of_dvd h9
    omega
  · refine ⟨(1 + 2 ^ a) / 3, by omega, ?_⟩
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)

lemma five_of_v3_mod4_eq_two {n : ℕ} (hUP : Erdos1052.IsUnitaryPerfect n)
    (h3mem : 3 ∈ n.primeFactors) (hv3 : n.factorization 3 % 4 = 2) :
    5 ∣ n ∧ 5 ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := hUP.2.ne'
  have heq : n.factorization 3 = 2 * (2 * (n.factorization 3 / 4) + 1) := by omega
  have h10 : 10 ∣ 1 + 3 ^ n.factorization 3 := by
    rw [add_comm, heq, pow_mul]
    have hd := Odd.nat_add_dvd_pow_add_pow (3 ^ 2) 1 ⟨n.factorization 3 / 4, rfl⟩
    simpa using hd
  have h5_fac : 5 ∣ 1 + 3 ^ n.factorization 3 := (by decide : 5 ∣ 10).trans h10
  have hprod_dvd : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
    rw [← prod_eq_two_mul hUP]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
  have h5n : 5 ∣ n := (by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left (h5_fac.trans hprod_dvd)
  exact ⟨h5n, Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5n, hn0⟩⟩

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨9 + A1 + A2 + A3 + A4, ?_⟩
  intro n hUP hnsq hOdd ha5 h3pow h9n hEven3 hge2 hqr
  dsimp only
  intro h3R hRne h3mem hcard hdvd1 hRdiv hsub
  by_cases ha11 : 11 ≤ padicValNat 2 n
  · have hn0 : n ≠ 0 := hUP.2.ne'
    obtain ⟨m3, hm3⟩ := hEven3
    have hv3_cases : n.factorization 3 % 4 = 2 ∨ 4 ∣ n.factorization 3 := by omega
    by_cases hd3 : 3 ∣ padicValNat 2 n
    · have ⟨ma, hma⟩ := hOdd
      have hmod6 : padicValNat 2 n % 6 = 3 := by omega
      have ha15 : 15 ≤ padicValNat 2 n := by omega
      have h9pow : 9 ∣ 2 ^ padicValNat 2 n + 1 := by
        have heqa : padicValNat 2 n = 3 * (2 * (padicValNat 2 n / 6) + 1) := by omega
        rw [heqa, pow_mul]
        have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 3) 1 ⟨padicValNat 2 n / 6, rfl⟩
        simpa using hd
      rcases hv3_cases with hv3_2 | hv3_4
      · obtain ⟨h5n, h5mem⟩ := five_of_v3_mod4_eq_two hUP h3mem hv3_2
        have := h1 n hUP hnsq hOdd ha15 hmod6 h9pow h9n hv3_2 hge2 h5n h5mem hqr
          h3R h3mem hcard hdvd1 hRdiv hsub
        omega
      · have hge4 : 4 ≤ n.factorization 3 := by omega
        have h81n : 81 ∣ n := by
          have h34 : 3 ^ 4 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hge4
          simpa using h34
        have := h2 n hUP hnsq hOdd ha15 hmod6 h9pow h81n hv3_4 hge4 hqr
          h3R h3mem hcard hdvd1 hRdiv hsub
        omega
    · obtain ⟨hno9, u, hu_eq, hcop3⟩ := two_pow_not_three_dvd_unit hOdd hd3
      have hR3 := hRdiv 3 h3R
      let P := (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase 3,
          (1 + r ^ n.factorization r)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p))
      have hR3' : 3 ^ n.factorization 3 ∣ 3 * (u * P) := by
        have hmul : (1 + 2 ^ padicValNat 2 n) *
            (∏ r ∈ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).erase 3,
              (1 + r ^ n.factorization r)) *
            (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) =
            3 * (u * P) := by
          dsimp [P]
          rw [hu_eq]
          ring
        rwa [hmul] at hR3
      rcases hv3_cases with hv3_2 | hv3_4
      · obtain ⟨h5n, h5mem⟩ := five_of_v3_mod4_eq_two hUP h3mem hv3_2
        have h9_div : 3 * 3 ∣ 3 * (u * P) :=
          ((Nat.pow_dvd_pow 3 hge2) : 3 ^ 2 ∣ 3 ^ n.factorization 3).trans hR3'
        have h3_uP : 3 ∣ u * P := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h9_div
        have h3_P : 3 ∣ P := hcop3.dvd_of_dvd_mul_left h3_uP
        have := h3 n hUP hnsq hOdd ha11 hd3 hno9 h9n hv3_2 hge2 h5n h5mem hqr
          h3R h3mem h3_P hcard hdvd1 hRdiv hsub
        omega
      · have hge4 : 4 ≤ n.factorization 3 := by omega
        have h81n : 81 ∣ n := by
          have h34 : 3 ^ 4 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hge4
          simpa using h34
        have h81_div : 3 * 27 ∣ 3 * (u * P) :=
          ((Nat.pow_dvd_pow 3 hge4) : 3 ^ 4 ∣ 3 ^ n.factorization 3).trans hR3'
        have h27_uP : 27 ∣ u * P := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp h81_div
        have hcop27 : Nat.Coprime 27 u := by simpa using hcop3.pow_left 3
        have h27_P : 27 ∣ P := hcop27.dvd_of_dvd_mul_left h27_uP
        have := h4 n hUP hnsq hOdd ha11 hd3 hno9 h81n hv3_4 hge4 hqr
          h3R h3mem h27_P hcard hdvd1 hRdiv hsub
        omega
  · have ⟨ma, hma⟩ := hOdd
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2_R1
