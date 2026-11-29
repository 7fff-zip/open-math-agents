import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1

/-!
# Multiplicative-order progression, Lifting-the-Exponent stratification, and single- vs multi-donor `q ^ j'` split

We reduce `Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2` (finiteness of strict `q`-undersaturated
witnesses `(2 ^ a + 1).factorization q < j`) into three components:

1. **`H1` (Multiplicative order & Lifting-the-Exponent theorem)**:
   - Whenever an odd prime `q` divides `2 ^ a₁ + 1`, there exists `d₀ ≥ 1` with `q ∣ 2 ^ d₀ + 1`
     such that `q ∣ 2 ^ a + 1 ↔ ∃ m, Odd m ∧ a = d₀ * m` for all `a : ℕ`.
   - For every odd prime `p`, `0 < X`, `p ∣ X + 1`, and odd `m`, Lifting-the-Exponent gives
     `(X ^ m + 1).factorization p = (X + 1).factorization p + m.factorization p`.
2. **Proved unconditionally in this reduction**:
   - Stratification over `e = m.factorization q ∈ Finset.range (j - 1)`: since
     `1 + e ≤ (2 ^ d₀ + 1).factorization q + e = (2 ^ a + 1).factorization q < j`, only finitely
     many `q`-adic exponents `e < j - 1` occur.
   - Setting `a₀ = d₀ * q ^ e`, `m' = ordCompl[q] m` (`Odd m'`, `¬ q ∣ m'`), and
     `v₀ = (2 ^ a₀ + 1).factorization q`, LTE gives `(2 ^ (a₀ * m') + 1).factorization q = v₀ < j`
     uniformly across the entire stratum, and squarefreeness of `ordCompl[q] (2 ^ (a₀ * m') + 1)`
     forces `Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1))`.
   - The base point `m' = 1` (`a = a₀`) is at most a singleton and is discharged unconditionally,
     restricting to `3 ≤ m'`.
   - Cancelling `q ^ v₀` with `j' = j - v₀ ≥ 1` yields the `q`-free LHS balance
     `ordCompl[q] (2 ^ a + 1) * ∏ p ∈ S', (1 + p) = 2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ S', p`
     with `q ^ j' ∣ ∏ p ∈ S', (1 + p)`.
   - Splitting by the cardinality of the `q`-donor set `{p ∈ S' | q ∣ 1 + p}`:
     - **`H2` (Unique `q`-donor)**: a unique `p₀ ∈ S'` satisfies `q ∣ 1 + p₀`, forcing the entire
       residual prime power `2 * q ^ j' ∣ 1 + p₀` onto a single shift.
     - **`H3` (Multi-donor `q`-collision)**: at least two distinct primes `p₁ < p₂` in `S'` satisfy
       `q ∣ 1 + p₁` and `q ∣ 1 + p₂`.
   - Formal necessity (`hypotheses_necessary : target → H2 ∧ H3`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2
-- Credit: @keiichisince1986-bot

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1

open scoped BigOperators

/-- Multiplicative-order progression for `q ∣ 2 ^ a + 1` and Lifting-the-Exponent for `X ^ m + 1`
at odd primes and odd exponents. -/
def H1 : Prop :=
  (∀ q a₁ : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a₁ + 1 →
    ∃ d₀ : ℕ, 1 ≤ d₀ ∧ q ∣ 2 ^ d₀ + 1 ∧
      ∀ a : ℕ, q ∣ 2 ^ a + 1 ↔ ∃ m : ℕ, Odd m ∧ a = d₀ * m) ∧
  (∀ p X m : ℕ, p.Prime → p ≠ 2 → 0 < X → p ∣ X + 1 → Odd m →
    (X ^ m + 1).factorization p = (X + 1).factorization p + m.factorization p)

/-- Unique `q`-donor stratum (`3 ≤ m'`, `1 ≤ j' = j - v₀`): a single prime `p₀ ∈ S'` absorbs the
entire residual `2 * q ^ j' ∣ 1 + p₀` after `q ^ v₀`-cancellation. -/
def H2 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p₀ ∈ S', 2 * q ^ j' ∣ 1 + p₀ ∧ ∀ p ∈ S'.erase p₀, ¬ q ∣ 1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ S', p}.Finite

/-- Multi-donor `q`-collision stratum (`3 ≤ m'`, `1 ≤ j' = j - v₀`): at least two distinct primes
`p₁ < p₂` in `S'` satisfy `q ∣ 1 + p₁` and `q ∣ 1 + p₂` after `q ^ v₀`-cancellation. -/
def H3 : Prop :=
  ∀ q k₀ v₀ j' a₀ : ℕ, q.Prime → q ≠ 2 → 2 ≤ k₀ → 1 ≤ v₀ → 1 ≤ j' →
    2 ^ (k₀ - 1) < q ^ (v₀ + j') → 1 ≤ a₀ → q ∣ 2 ^ a₀ + 1 →
    (2 ^ a₀ + 1).factorization q = v₀ →
    {m' : ℕ | 3 ≤ m' ∧ Odd m' ∧ ¬ q ∣ m' ∧ Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) ∧
      let a := a₀ * m'
      k₀ ≤ a ∧ 5 ≤ a ∧ (2 ^ a + 1).factorization q = v₀ ∧
      1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
      ∃ S' : Finset ℕ, 2 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (∃ p₁ ∈ S', ∃ p₂ ∈ S', p₁ < p₂ ∧ q ∣ 1 + p₁ ∧ q ∣ 1 + p₂) ∧
        q ^ j' ∣ ∏ p ∈ S', (1 + p) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        ordCompl[q] (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
          2 ^ (a + 1 - k₀) * q ^ j' * ∏ p ∈ S', p}.Finite

/-- By LTE and `Squarefree (ordCompl[q] (2 ^ (a₀ * m') + 1))`, no prime factor of
`ordCompl[q] (2 ^ a₀ + 1)` can divide `m'`. -/
theorem coprime_of_lte_and_squarefree {q a₀ m' : ℕ}
    (hlte : ∀ p X m : ℕ, p.Prime → p ≠ 2 → 0 < X → p ∣ X + 1 → Odd m →
      (X ^ m + 1).factorization p = (X + 1).factorization p + m.factorization p)
    (hq : q.Prime) (hm_odd : Odd m')
    (hsq : Squarefree (ordCompl[q] (2 ^ (a₀ * m') + 1))) :
    Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) := by
  refine Nat.Coprime.symm (Nat.coprime_of_dvd fun r hrp hr_ord hr_m => ?_)
  have hr_2a0 : r ∣ 2 ^ a₀ + 1 := hr_ord.trans (Nat.ordCompl_dvd (2 ^ a₀ + 1) q)
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hm_odd
    have h2 : 2 ∣ m' := hr_m
    omega
  have hr_neq : r ≠ q := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hq (by positivity : 2 ^ a₀ + 1 ≠ 0) hr_ord
  have hpow_eq : (2 ^ a₀) ^ m' + 1 = 2 ^ (a₀ * m') + 1 := by rw [← pow_mul]
  have hv := hlte r (2 ^ a₀) m' hrp hr_ne2 (by positivity) hr_2a0 hm_odd
  rw [hpow_eq] at hv
  have hv1 : 1 ≤ (2 ^ a₀ + 1).factorization r :=
    (hrp.dvd_iff_one_le_factorization (by positivity)).mp hr_2a0
  have hv2 : 1 ≤ m'.factorization r :=
    (hrp.dvd_iff_one_le_factorization hm_odd.pos.ne').mp hr_m
  have hge2 : 2 ≤ (2 ^ (a₀ * m') + 1).factorization r := by omega
  have hr2_dvd : r ^ 2 ∣ 2 ^ (a₀ * m') + 1 :=
    (hrp.pow_dvd_iff_le_factorization (by positivity)).mpr hge2
  have hcop_rq : (r ^ 2).Coprime (q ^ (2 ^ (a₀ * m') + 1).factorization q) :=
    ((hrp.coprime_iff_not_dvd.mpr fun h =>
      hr_neq ((hq.dvd_iff_eq hrp.ne_one).mp h).symm).pow_left 2).pow_right _
  have hproj := Nat.ordProj_mul_ordCompl_eq_self (2 ^ (a₀ * m') + 1) q
  have hr2_ord : r ^ 2 ∣ ordCompl[q] (2 ^ (a₀ * m') + 1) := by
    rw [← hproj, mul_comm] at hr2_dvd
    exact hcop_rq.dvd_of_dvd_mul_right hr2_dvd
  have hrunit : IsUnit r := hsq r (by simpa [sq] using hr2_ord)
  exact hrp.not_isUnit hrunit

/-- Both `H2` and `H3` are formally necessary consequences of the target. -/
theorem hypotheses_necessary
    (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1.H2) : H2 ∧ H3 := by
  constructor
  · intro q k₀ v₀ j' a₀ hq hq2 hk₀ hv₀ hj' hwin ha₀ _ _
    have hfin := h q k₀ (v₀ + j') hq hq2 hk₀ (by omega) hwin
    have hinj : Function.Injective (fun m' : ℕ => a₀ * m') :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left ha₀ he
    refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
    rintro _ ⟨m', ⟨_, _, _, _, hka, h5a, hfv, hgt, hsq, S', hS1, hSc, hSp,
      ⟨p₀, hp₀S, h2qj_p₀, _⟩, hord, heq⟩, rfl⟩
    dsimp only
    have hproj : q ^ v₀ * ordCompl[q] (2 ^ (a₀ * m') + 1) = 2 ^ (a₀ * m') + 1 := by
      rw [congrArg (q ^ ·) hfv.symm]
      exact Nat.ordProj_mul_ordCompl_eq_self (2 ^ (a₀ * m') + 1) q
    have hq_dvd : q ∣ 2 ^ (a₀ * m') + 1 :=
      (dvd_pow_self q (by omega : v₀ ≠ 0)).trans ⟨ordCompl[q] (2 ^ (a₀ * m') + 1), hproj.symm⟩
    have hq_p₀ : q ∣ 1 + p₀ :=
      ((dvd_pow_self q (by omega : j' ≠ 0)).trans (dvd_mul_left (q ^ j') 2)).trans h2qj_p₀
    refine ⟨hka, h5a, hq_dvd, by omega, hgt, hsq, S', hS1, hSc, hSp, ⟨p₀, hp₀S, hq_p₀⟩, hord, ?_⟩
    calc
      (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p)
          = q ^ v₀ * (ordCompl[q] (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p)) :=
            (congrArg (· * ∏ p ∈ S', (1 + p)) hproj.symm).trans (mul_assoc _ _ _)
      _ = q ^ v₀ * (2 ^ (a₀ * m' + 1 - k₀) * q ^ j' * ∏ p ∈ S', p) := by rw [heq]
      _ = 2 ^ (a₀ * m' + 1 - k₀) * q ^ (v₀ + j') * ∏ p ∈ S', p := by
            rw [pow_add]; ring
  · intro q k₀ v₀ j' a₀ hq hq2 hk₀ hv₀ hj' hwin ha₀ _ _
    have hfin := h q k₀ (v₀ + j') hq hq2 hk₀ (by omega) hwin
    have hinj : Function.Injective (fun m' : ℕ => a₀ * m') :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left ha₀ he
    refine Set.Finite.of_finite_image (hfin.subset ?_) hinj.injOn
    rintro _ ⟨m', ⟨_, _, _, _, hka, h5a, hfv, hgt, hsq, S', hS2, hSc, hSp,
      ⟨p₁, hp₁S, _, _, _, hq_p₁, _⟩, _, hord, heq⟩, rfl⟩
    dsimp only
    have hproj : q ^ v₀ * ordCompl[q] (2 ^ (a₀ * m') + 1) = 2 ^ (a₀ * m') + 1 := by
      rw [congrArg (q ^ ·) hfv.symm]
      exact Nat.ordProj_mul_ordCompl_eq_self (2 ^ (a₀ * m') + 1) q
    have hq_dvd : q ∣ 2 ^ (a₀ * m') + 1 :=
      (dvd_pow_self q (by omega : v₀ ≠ 0)).trans ⟨ordCompl[q] (2 ^ (a₀ * m') + 1), hproj.symm⟩
    refine ⟨hka, h5a, hq_dvd, by omega, hgt, hsq, S', by omega, hSc, hSp,
      ⟨p₁, hp₁S, hq_p₁⟩, hord, ?_⟩
    calc
      (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p)
          = q ^ v₀ * (ordCompl[q] (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p)) :=
            (congrArg (· * ∏ p ∈ S', (1 + p)) hproj.symm).trans (mul_assoc _ _ _)
      _ = q ^ v₀ * (2 ^ (a₀ * m' + 1 - k₀) * q ^ j' * ∏ p ∈ S', p) := by rw [heq]
      _ = 2 ^ (a₀ * m' + 1 - k₀) * q ^ (v₀ + j') * ∏ p ∈ S', p := by
            rw [pow_add]; ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1.H2 := by
  classical
  intro hlte_all huniq hmulti q k₀ j hq hq2 hk₀ hj hwin
  set A := {a : ℕ | k₀ ≤ a ∧ 5 ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q < j ∧
    1 < ordCompl[q] (2 ^ a + 1) ∧ Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
    ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (∃ p ∈ S', q ∣ 1 + p) ∧
      ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}
  by_cases hempty : A = ∅
  · rw [hempty]
    exact Set.finite_empty
  obtain ⟨a₁, ha₁⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨d₀, hd₀_pos, hqd₀, hprog⟩ := hlte_all.1 q a₁ hq hq2 ha₁.2.2.1
  let Stratum (e : ℕ) : Set ℕ :=
    {a ∈ A | ∃ m' : ℕ, Odd m' ∧ ¬ q ∣ m' ∧ a = (d₀ * q ^ e) * m'}
  have hA_sub : A ⊆ ⋃ e ∈ (Finset.range (j - 1) : Set ℕ), Stratum e := by
    intro a ha
    obtain ⟨m, hm_odd, rfl⟩ := (hprog _).mp ha.2.2.1
    have hv_m := hlte_all.2 q (2 ^ d₀) m hq hq2 (by positivity) hqd₀ hm_odd
    rw [← pow_mul] at hv_m
    have hvd₀ : 1 ≤ (2 ^ d₀ + 1).factorization q :=
      (hq.dvd_iff_one_le_factorization (by positivity)).mp hqd₀
    have hfac_lt : (2 ^ (d₀ * m) + 1).factorization q < j := ha.2.2.2.1
    set e := m.factorization q
    have he_lt : e < j - 1 := by omega
    set m' := ordCompl[q] m
    have hm_split : q ^ e * m' = m := Nat.ordProj_mul_ordCompl_eq_self m q
    have hm'_odd : Odd m' := hm_odd.of_dvd_nat (Nat.ordCompl_dvd m q)
    have hnot_qm' : ¬ q ∣ m' := Nat.not_dvd_ordCompl hq hm_odd.pos.ne'
    refine Set.mem_iUnion₂.mpr ⟨e, Finset.mem_coe.mpr (Finset.mem_range.mpr he_lt), ha, m',
      hm'_odd, hnot_qm', ?_⟩
    calc
      d₀ * m = d₀ * (q ^ e * m') := by rw [hm_split]
      _ = (d₀ * q ^ e) * m' := by ring
  refine ((Finset.range (j - 1)).finite_toSet.biUnion fun e he => ?_).subset hA_sub
  set a₀ := d₀ * q ^ e
  have ha₀_pos : 1 ≤ a₀ := Nat.mul_pos hd₀_pos (pow_pos hq.pos e)
  have hqe_odd : Odd (q ^ e) := (hq.odd_of_ne_two hq2).pow
  have hqa₀ : q ∣ 2 ^ a₀ + 1 := (hprog a₀).mpr ⟨q ^ e, hqe_odd, rfl⟩
  set v₀ := (2 ^ a₀ + 1).factorization q
  have hv₀_pos : 1 ≤ v₀ :=
    (hq.dvd_iff_one_le_factorization (by positivity)).mp hqa₀
  by_cases hstr_empty : Stratum e = ∅
  · rw [hstr_empty]
    exact Set.finite_empty
  obtain ⟨a_wit, ⟨ha_witA, m'_wit, hm'_wit_odd, hnot_q_wit, h_eq_wit⟩⟩ :=
    Set.nonempty_iff_ne_empty.mpr hstr_empty
  have hv_wit : (2 ^ a_wit + 1).factorization q = v₀ := by
    rw [h_eq_wit]
    have hv := hlte_all.2 q (2 ^ a₀) m'_wit hq hq2 (by positivity) hqa₀ hm'_wit_odd
    rw [← pow_mul, Nat.factorization_eq_zero_of_not_dvd hnot_q_wit, add_zero] at hv
    exact hv
  have hv₀_lt_j : v₀ < j := hv_wit ▸ ha_witA.2.2.2.1
  set j' := j - v₀
  have hj'_pos : 1 ≤ j' := by omega
  have hj_eq : v₀ + j' = j := by omega
  have hfin1 := huniq q k₀ v₀ j' a₀ hq hq2 hk₀ hv₀_pos hj'_pos (hj_eq.symm ▸ hwin) ha₀_pos hqa₀ rfl
  have hfin2 := hmulti q k₀ v₀ j' a₀ hq hq2 hk₀ hv₀_pos hj'_pos (hj_eq.symm ▸ hwin) ha₀_pos hqa₀ rfl
  refine (((Set.finite_singleton a₀).union (hfin1.image (fun m' => a₀ * m'))).union
    (hfin2.image (fun m' => a₀ * m'))).subset ?_
  rintro a ⟨⟨hka, h5a, _, _, hgt, hsq, S', hS1, hSc, hSp, ⟨p_don, hp_donS, hq_don⟩, hord, heq⟩,
    m', hm'_odd, hnot_qm', rfl⟩
  by_cases hm'1 : m' ≤ 1
  · have hm'_eq1 : m' = 1 := by have := hm'_odd.pos; omega
    subst hm'_eq1
    exact Or.inl (Or.inl (by simp [a₀]))
  have hm'3 : 3 ≤ m' := by
    obtain ⟨t, ht⟩ := hm'_odd
    omega
  have hv_a : (2 ^ (a₀ * m') + 1).factorization q = v₀ := by
    have hv := hlte_all.2 q (2 ^ a₀) m' hq hq2 (by positivity) hqa₀ hm'_odd
    rw [← pow_mul, Nat.factorization_eq_zero_of_not_dvd hnot_qm', add_zero] at hv
    exact hv
  have hcop_m' : Nat.Coprime m' (ordCompl[q] (2 ^ a₀ + 1)) :=
    coprime_of_lte_and_squarefree hlte_all.2 hq hm'_odd hsq
  have hproj : q ^ v₀ * ordCompl[q] (2 ^ (a₀ * m') + 1) = 2 ^ (a₀ * m') + 1 := by
    rw [congrArg (q ^ ·) hv_a.symm]
    exact Nat.ordProj_mul_ordCompl_eq_self (2 ^ (a₀ * m') + 1) q
  have hcancel : ordCompl[q] (2 ^ (a₀ * m') + 1) * (∏ p ∈ S', (1 + p)) =
      2 ^ (a₀ * m' + 1 - k₀) * q ^ j' * ∏ p ∈ S', p := by
    have hmul : q ^ v₀ * (ordCompl[q] (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p)) =
        q ^ v₀ * (2 ^ (a₀ * m' + 1 - k₀) * q ^ j' * ∏ p ∈ S', p) := by
      calc
        q ^ v₀ * (ordCompl[q] (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p))
            = (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p) := by rw [← mul_assoc, hproj]
        _ = 2 ^ (a₀ * m' + 1 - k₀) * q ^ j * ∏ p ∈ S', p := heq
        _ = 2 ^ (a₀ * m' + 1 - k₀) * q ^ (v₀ + j') * ∏ p ∈ S', p := by rw [hj_eq]
        _ = q ^ v₀ * (2 ^ (a₀ * m' + 1 - k₀) * q ^ j' * ∏ p ∈ S', p) := by rw [pow_add]; ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos v₀) hmul
  have hqj'_dvd : q ^ j' ∣ ∏ p ∈ S', (1 + p) := by
    have hdvd : q ^ j' ∣ ordCompl[q] (2 ^ (a₀ * m') + 1) * ∏ p ∈ S', (1 + p) := by
      rw [hcancel]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hcop_q : (q ^ j').Coprime (ordCompl[q] (2 ^ (a₀ * m') + 1)) :=
      (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).pow_left _
    exact hcop_q.dvd_of_dvd_mul_left hdvd
  set D := S'.filter (fun p => q ∣ 1 + p)
  have hp_donD : p_don ∈ D := Finset.mem_filter.mpr ⟨hp_donS, hq_don⟩
  by_cases hD_single : D.card ≤ 1
  · have hall_eq : ∀ p ∈ S'.erase p_don, ¬ q ∣ 1 + p := by
      intro p hp_er hqp
      have hpD : p ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hp_er, hqp⟩
      have hpeq : p = p_don := Finset.card_le_one_iff.mp hD_single hpD hp_donD
      exact (Finset.ne_of_mem_erase hp_er) hpeq
    have hsplit_prod : (1 + p_don) * ∏ p ∈ S'.erase p_don, (1 + p) = ∏ p ∈ S', (1 + p) :=
      Finset.mul_prod_erase S' (fun p => 1 + p) hp_donS
    rw [← hsplit_prod, mul_comm] at hqj'_dvd
    have hcop_er : (q ^ j').Coprime (∏ p ∈ S'.erase p_don, (1 + p)) :=
      (Nat.Coprime.prod_right fun p hp =>
        hq.coprime_iff_not_dvd.mpr (hall_eq p hp)).pow_left _
    have hqj_p₀ : q ^ j' ∣ 1 + p_don := hcop_er.dvd_of_dvd_mul_left hqj'_dvd
    have h2_p₀ : 2 ∣ 1 + p_don := by
      obtain ⟨u, hu⟩ := (hSp p_don hp_donS).1.odd_of_ne_two (hSp p_don hp_donS).2.1
      exact ⟨u + 1, by omega⟩
    have hcop_2q : Nat.Coprime 2 (q ^ j') :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd =>
        hq2 ((hq.dvd_iff_eq (by decide : 2 ≠ 1)).mp hd)).pow_right _
    have h2qj_p₀ : 2 * q ^ j' ∣ 1 + p_don := hcop_2q.mul_dvd_of_dvd_of_dvd h2_p₀ hqj_p₀
    exact Or.inl (Or.inr ⟨m', ⟨hm'3, hm'_odd, hnot_qm', hcop_m', hka, h5a, hv_a, hgt, hsq,
      S', hS1, hSc, hSp, ⟨p_don, hp_donS, h2qj_p₀, hall_eq⟩, hord, hcancel⟩, rfl⟩)
  · have hD2 : 1 < D.card := by omega
    obtain ⟨x, hxD, y, hyD, hxy⟩ := Finset.one_lt_card.mp hD2
    obtain ⟨hxS, hqx⟩ := Finset.mem_filter.mp hxD
    obtain ⟨hyS, hqy⟩ := Finset.mem_filter.mp hyD
    have hS2 : 2 ≤ S'.card := by
      have hsub : D ⊆ S' := Finset.filter_subset _ _
      exact (show 2 ≤ D.card by omega).trans (Finset.card_le_card hsub)
    rcases lt_or_gt_of_ne hxy with hlt | hgt_xy
    · exact Or.inr ⟨m', ⟨hm'3, hm'_odd, hnot_qm', hcop_m', hka, h5a, hv_a, hgt, hsq,
        S', hS2, hSc, hSp, ⟨x, hxS, y, hyS, hlt, hqx, hqy⟩, hqj'_dvd, hord, hcancel⟩, rfl⟩
    · exact Or.inr ⟨m', ⟨hm'3, hm'_odd, hnot_qm', hcop_m', hka, h5a, hv_a, hgt, hsq,
        S', hS2, hSc, hSp, ⟨y, hyS, x, hxS, hgt_xy, hqy, hqx⟩, hqj'_dvd, hord, hcancel⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1
