import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R5.H2.R1.H3.R2 of step Erdos1052.erdos_1052.R5.H2.R1.H3
-- Credit: @bennybuoy

/-!
# Zsigmondy obstruction for the linear prime cap

For a unitary perfect `n` with `a = v_2(n)`, the unitary factor `1 + 2^a` divides
`∏ (1 + p^{v_p(n)}) = 2n`, so every prime factor of `2^a + 1` divides `n`. Zsigmondy's
theorem gives (for large `a`) a primitive prime `q ∣ 2^a + 1` with `q ≡ 1 (mod 2a)`,
hence `q > 2a`. Consequently the cap `q ≤ 2a` can only hold vacuously for large `a`, and the
step is reduced to:
1. `H1`: Zsigmondy for `2^a + 1`: a prime factor exceeding `2a` exists for all large `a`.
2. `H2`: the open core: for large `a`, such a large prime factor of `2^a + 1` cannot divide a
   unitary perfect `n` with `v_2(n) = a` (equivalently `v_2` is bounded on unitary perfect numbers).
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2

/-- Zsigmondy-type: `2^a + 1` has a prime factor larger than `2a` for all large `a`. -/
def H1 : Prop :=
  ∃ A₀ : ℕ, ∀ a : ℕ, A₀ < a → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧ 2 * a < q

/-- Open core: a large prime factor of `2^a + 1` never divides a unitary perfect `n`
with `v_2(n) = a` once `a` is large. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → 2 * padicValNat 2 n < q → ¬ q ∣ n

theorem upw1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upw1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upw1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upw1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upw1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upw1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upw1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upw1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upw1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upw1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upw1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upw1052_pf_prod n T hT
  · intro d hd
    exact upw1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upw1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upw1052_sum_eq_prod n h.2, upw1052_sum_all n h.2, h.1]
  ring


lemma two_pow_add_one_dvd (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
  rw [← upw1052_formula n h]
  have hn : n ≠ 0 := h.2.ne'
  have h2 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn⟩
    exact dvd_trans (pow_dvd_pow 2 ha) (by simpa using pow_padicValNat_dvd (p := 2) (n := n))
  have hf : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  simpa [hf, add_comm] using this

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R1.H3 := by
  intro h1 h2
  obtain ⟨A₀, hA₀⟩ := h1
  obtain ⟨A, hA⟩ := h2
  refine ⟨max A A₀, fun n hn hgt ha _ _ _ _ => ?_⟩
  exfalso
  obtain ⟨q, hq, hqd, hqlt⟩ := hA₀ _ (lt_of_le_of_lt (le_max_right _ _) hgt)
  have hdiv := dvd_trans hqd (two_pow_add_one_dvd n hn ha)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : (2 : ℕ) ∣ 1 := by
      have h' := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0))).1 hqd
      exact h'
    omega
  have hqn : q ∣ n := by
    rcases (Nat.Prime.dvd_mul hq).1 hdiv with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h) hq2
    · exact h
  exact hA n hn (lt_of_le_of_lt (le_max_left _ _) hgt) q hq hqd hqlt hqn

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2
