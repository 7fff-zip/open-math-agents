import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2

/-!
For the largest prime divisor with odd exponent, the linear factor p + 1 of
every odd-exponent component with p odd is coprime to that prime. Its odd
valuation must therefore come from the factor at 2, the even-exponent
components, or the quotients left after removing the linear factors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R5
open OMA.R_Erdos1052_erdos_1052_R5_H2_R2

private lemma odd_component_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hpq : p ≤ q) (he : Odd e) :
    (1 + p ^ e).factorization q = ((1 + p ^ e) / (p + 1)).factorization q := by
  have htwo : 2 ∣ p + 1 := even_iff_two_dvd.mp (hp.odd_of_ne_two hp2).add_one
  have hcop := (Nat.coprime_primes Nat.prime_two hq).mpr hq2.symm
  have hnot : ¬ q ∣ p + 1 := by
    intro hdiv
    have hle := Nat.le_of_dvd (by positivity : 0 < p + 1)
      (hcop.mul_dvd_of_dvd_of_dvd htwo hdiv)
    have := hq.one_lt
    omega
  have hmul : (p + 1) * ((1 + p ^ e) / (p + 1)) = 1 + p ^ e :=
    Nat.mul_div_cancel' (succ_dvd_one_add_pow_odd hp.one_lt.le he)
  have hnonzero : (1 + p ^ e) / (p + 1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmul
    exact (by positivity : 0 < 1 + p ^ e).ne hmul
  calc
    (1 + p ^ e).factorization q =
        ((p + 1) * ((1 + p ^ e) / (p + 1))).factorization q := by rw [hmul]
    _ = ((1 + p ^ e) / (p + 1)).factorization q := by
      rw [Nat.factorization_mul (by positivity) hnonzero, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]

private lemma even_component_valuation {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors.erase 2) (he : Even (n.factorization p))
    (hq : q.Prime) (hq2 : q ≠ 2) (hmod : q % 4 ≠ 1) :
    (1 + p ^ n.factorization p).factorization q = 0 := by
  obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpmem
  have ⟨_, _, _, hstruct⟩ :=
    even_exp_structure hn hprime (Nat.dvd_of_mem_primeFactors hpmem) hp2 he
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have htwo : 2 ∣ 1 + p ^ n.factorization p := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hprime.odd_of_ne_two hp2).pow.add_one
  rw [← Nat.mul_div_cancel' htwo] at hd
  rcases hq.dvd_mul.mp hd with hqdiv | hhalf
  · exact hq2 (Nat.prime_two.eq_one_or_self_of_dvd q hqdiv |>.resolve_left hq.ne_one)
  · exact hmod (hstruct q hq hhalf).2.1

private lemma valuation_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2)
    (hmax : ∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) :
    n.factorization q =
      (1 + 2 ^ n.factorization 2).factorization q +
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Even (n.factorization p)),
        (1 + p ^ n.factorization p).factorization q) +
      (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p)),
        ((1 + p ^ n.factorization p) / (p + 1)).factorization q) := by
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat (one_le_padicValNat_two hn)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hqndvd : ¬ q ∣ 2 := by
    intro hd
    exact hq2 (Nat.prime_two.eq_one_or_self_of_dvd q hd |>.resolve_left hq.ne_one)
  have hmul := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hmul
  have hval := congrArg (fun m : ℕ => m.factorization q) hmul
  have hprod : (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => by positivity
  rw [Nat.factorization_mul (by positivity) hprod,
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hn.2.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqndvd,
    zero_add, Nat.factorization_prod_apply (fun _ _ => by positivity)] at hval
  rw [← hval, ← Finset.sum_filter_add_sum_filter_not _ (fun p => Even (n.factorization p)),
    ← add_assoc]
  congr 1
  have hfilter : (n.primeFactors.erase 2).filter (fun p => ¬ Even (n.factorization p)) =
      (n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p)) := by
    ext p
    simp only [Finset.mem_filter, Nat.not_even_iff_odd]
  rw [hfilter]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp2, hpmem⟩ := Finset.mem_erase.mp hp
  exact odd_component_valuation (Nat.prime_of_mem_primeFactors hpmem) hp2 hq hq2
    (hmax p hpmem he) he

/-- The valuation supplied by the factor at 2 is eventually even at the
largest odd-exponent prime when that prime exceeds twice the 2-adic valuation. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    q ∈ n.primeFactors → Odd (n.factorization q) → 2 * padicValNat 2 n < q →
    (∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) →
    Even ((1 + 2 ^ n.factorization 2).factorization q)

/-- At such a prime congruent to 1 modulo 4, the even-exponent odd-prime
components eventually supply an even total valuation. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    q ∈ n.primeFactors → Odd (n.factorization q) → 2 * padicValNat 2 n < q →
    (∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) → q % 4 = 1 →
    Even (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Even (n.factorization p)),
      (1 + p ^ n.factorization p).factorization q)

/-- The quotients of odd-exponent components by their linear factors
eventually supply an even total valuation at the largest odd-exponent prime. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → A < padicValNat 2 n →
    q ∈ n.primeFactors → Odd (n.factorization q) → 2 * padicValNat 2 n < q →
    (∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ q) →
    Even (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Odd (n.factorization p)),
      ((1 + p ^ n.factorization p) / (p + 1)).factorization q)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2.H1 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩ ⟨A₃, h₃⟩
  let A := max (max A₁ A₂) A₃
  refine ⟨A, ?_⟩
  intro n hn hA _ q hq hqn hodd _ _
  by_contra! hlarge
  let S := n.primeFactors.filter (fun p => Odd (n.factorization p))
  have hmem : q ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩, hodd⟩
  have hS : S.Nonempty := ⟨q, hmem⟩
  let r := S.max' hS
  have hrS : r ∈ S := Finset.max'_mem _ _
  obtain ⟨hr, hrodd⟩ := Finset.mem_filter.mp hrS
  have hmax : ∀ p ∈ n.primeFactors, Odd (n.factorization p) → p ≤ r :=
    fun p hp he => Finset.le_max' S p (Finset.mem_filter.mpr ⟨hp, he⟩)
  have hrlarge := hlarge.trans_le (hmax q (Finset.mem_filter.mp hmem).1 hodd)
  have ha := one_le_padicValNat_two hn
  have hr2 : r ≠ 2 := by omega
  have hrprime := Nat.prime_of_mem_primeFactors hr
  have hseed := h₁ n r hn (lt_of_le_of_lt ((le_max_left A₁ A₂).trans (le_max_left _ _)) hA)
    hr hrodd hrlarge hmax
  have hquot := h₃ n r hn (lt_of_le_of_lt (le_max_right _ _) hA) hr hrodd hrlarge hmax
  have heven : Even (∑ p ∈ (n.primeFactors.erase 2).filter (fun p => Even (n.factorization p)),
      (1 + p ^ n.factorization p).factorization r) := by
    by_cases hmod : r % 4 = 1
    · exact h₂ n r hn (lt_of_le_of_lt ((le_max_right A₁ A₂).trans (le_max_left _ _)) hA)
        hr hrodd hrlarge hmax hmod
    · rw [Finset.sum_eq_zero]
      · exact ⟨0, rfl⟩
      · intro p hp
        obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
        exact even_component_valuation hn hp he hrprime hr2 hmod
  exact (Nat.not_even_iff_odd.mpr hrodd) (valuation_balance hn hrprime hr2 hmax ▸
    ((hseed.add heven).add hquot))

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1
