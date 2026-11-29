import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

/-!
Write the odd part as K times a squarefree product over T, putting each repeated
prime power wholly into K. If M is this odd part and U its unitary divisor sum,
then U has valuation a + 1, where a is the exponent of two in n. Cancelling the
even component in the product formula gives U + 2 oddPart(U) = 2 M.
Thus the completion problem for fixed K can be stated entirely in odd primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1

/-- Uniform bound on the product of the repeated odd prime powers. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n p c : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → p + 1 = 2 ^ c →
    (∏ q ∈ (n.primeFactors.erase 2).filter (fun q => 2 ≤ n.factorization q),
      q ^ n.factorization q) ≤ B

/-- For fixed K, finitely many primes occur in its squarefree completions satisfying
the odd-part equation and the minimum-prime condition. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ P : Finset ℕ, ∀ (T : Finset ℕ) (p c : ℕ), 1 < K →
    p ∈ T → 2 < p → p + 1 = 2 ^ c →
    (∀ q ∈ K.primeFactors, p < q ∧ 2 ≤ K.factorization q) →
    (∀ q ∈ T, Nat.Prime q ∧ p ≤ q ∧ q ∉ K.primeFactors) →
    let U := (∏ q ∈ K.primeFactors, (1 + q ^ K.factorization q)) * ∏ q ∈ T, (1 + q)
    U + 2 * (U / 2 ^ padicValNat 2 U) = 2 * K * ∏ q ∈ T, q → T ⊆ P

lemma odd_part_equation {n a M U : ℕ} (hn : 0 < n) (ha : a = padicValNat 2 n)
    (ha0 : 0 < a) (hnM : 2 ^ a * M = n) (hs : (1 + 2 ^ a) * U = 2 * n) :
    padicValNat 2 U = a + 1 ∧ U + 2 * (U / 2 ^ padicValNat 2 U) = 2 * M := by
  have hu : U ≠ 0 := by rintro rfl; simp_all
  have he : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  have ho : ¬ 2 ∣ 1 + 2 ^ a := by omega
  have hv := congrArg (padicValNat 2) hs
  rw [padicValNat.mul (by positivity) hu, padicValNat.eq_zero_of_not_dvd ho,
    padicValNat.mul (by decide) hn.ne', padicValNat_self] at hv
  have hvu : padicValNat 2 U = a + 1 := by omega
  refine ⟨hvu, ?_⟩
  have hcancel := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := 2) (n := U))
  rw [hvu, pow_succ] at hcancel
  rw [hvu, pow_succ]
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ a)
  rw [← hnM] at hs
  nlinarith only [hs, hcancel]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H2 := by
  classical
  rintro ⟨B, hB⟩ hcompletion
  choose P hP using hcompletion
  let cap (K : ℕ) := (∏ q ∈ K.primeFactors, (1 + q ^ K.factorization q)) *
    ∏ q ∈ P K, (1 + q)
  refine ⟨(Finset.range (B + 1)).sup (fun K => padicValNat 2 (cap K)), ?_⟩
  intro n p c hn hsq hp hp2 hmin hep hc
  let a := padicValNat 2 n
  by_cases ha : a = 0
  · change a ≤ _
    simp [ha]
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by change 1 ≤ a; omega), hn.2.ne'⟩
  have he2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  let O := n.primeFactors.erase 2
  let R := O.filter (fun q => 2 ≤ n.factorization q)
  let T := O \ R
  let K := ∏ q ∈ R, q ^ n.factorization q
  have hRO : R ⊆ O := Finset.filter_subset _ _
  have hRn : R ⊆ n.primeFactors := hRO.trans (Finset.erase_subset _ _)
  have hKR : K.primeFactors = R := primeFactors_ppart hRn
  have hKexp {q : ℕ} (hq : q ∈ R) : K.factorization q = n.factorization q := by
    simpa [K, hq] using factorization_ppart hRn q
  have hT {q : ℕ} (hq : q ∈ T) : q ∈ n.primeFactors ∧ q ≠ 2 ∧ n.factorization q = 1 := by
    obtain ⟨ho, hr⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ho
    have hpos := (Nat.prime_of_mem_primeFactors hm).factorization_pos_of_dvd hn.2.ne'
      (Nat.dvd_of_mem_primeFactors hm)
    have hlt : ¬ 2 ≤ n.factorization q := fun h => hr (Finset.mem_filter.mpr ⟨ho, h⟩)
    exact ⟨hm, hne, by omega⟩
  have split (f : ℕ → ℕ) :
      (f (2 ^ a) * ((∏ q ∈ R, f (q ^ n.factorization q)) * ∏ q ∈ T, f q)) =
        ∏ q ∈ n.primeFactors, f (q ^ n.factorization q) := by
    have ht : (∏ q ∈ T, f q) = ∏ q ∈ T, f (q ^ n.factorization q) :=
      Finset.prod_congr rfl fun q hq => by rw [(hT hq).2.2, pow_one]
    rw [ht, mul_comm (∏ q ∈ R, f (q ^ n.factorization q)), Finset.prod_sdiff hRO, ← he2]
    exact Finset.mul_prod_erase n.primeFactors (fun q => f (q ^ n.factorization q)) h2
  let M := K * ∏ q ∈ T, q
  let U := (∏ q ∈ K.primeFactors, (1 + q ^ K.factorization q)) * ∏ q ∈ T, (1 + q)
  have hnM : 2 ^ a * M = n := (split id).trans (prod_primeFactors_pow_self hn.2.ne')
  have hs : (1 + 2 ^ a) * U = 2 * n := by
    have heq : (∏ q ∈ K.primeFactors, (1 + q ^ K.factorization q)) =
        ∏ q ∈ R, (1 + q ^ n.factorization q) := by
      rw [hKR]
      exact Finset.prod_congr rfl fun q hq => by rw [hKexp hq]
    unfold U
    rw [heq]
    exact (split (fun x => 1 + x)).trans (prod_eq_two_mul hn)
  obtain ⟨hv, hodd⟩ := odd_part_equation hn.2 (a := a) rfl (by omega) hnM hs
  have hTK : 1 < K := by
    have hK0 : K ≠ 0 := ppart_ne_zero hRn
    by_contra! h
    have hK1 : K = 1 := by omega
    apply hsq
    change Squarefree (n / 2 ^ a)
    rw [← hnM, Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ a)]
    simp only [M, hK1, one_mul]
    have hpT (q) (hq : q ∈ T) := Nat.prime_of_mem_primeFactors (hT hq).1
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun q hq r hr hqr => ?_)
      fun q hq => (hpT q hq).squarefree
    exact (Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hpT q hq) (hpT r hr)).mpr hqr))
  have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp⟩,
    fun hr => by have := (Finset.mem_filter.mp hr).2; omega⟩
  have hpgt : 2 < p := by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  have hsub : T ⊆ P K := by
    apply hP K T p c hTK hpT hpgt hc
    · intro q hq
      rw [hKR] at hq
      obtain ⟨ho, he⟩ := Finset.mem_filter.mp hq
      have hle := hmin q (hRn hq) (Finset.mem_erase.mp ho).1
      have hne : p ≠ q := by rintro rfl; omega
      exact ⟨lt_of_le_of_ne hle hne, (hKexp hq).symm ▸ he⟩
    · intro q hq
      exact ⟨Nat.prime_of_mem_primeFactors (hT hq).1, hmin q (hT hq).1 (hT hq).2.1,
        hKR ▸ (Finset.mem_sdiff.mp hq).2⟩
    · simpa only [M, mul_assoc] using hodd
  have hdiv : U ∣ cap K := Nat.mul_dvd_mul_left _
    (Finset.prod_dvd_prod_of_subset T (P K) (fun q => 1 + q) hsub)
  have hpos : 0 < cap K := by dsimp [cap]; positivity
  have hle : padicValNat 2 U ≤ padicValNat 2 (cap K) :=
    (padicValNat_dvd_iff_le hpos.ne').mp (pow_padicValNat_dvd.trans hdiv)
  have hmem : K ∈ Finset.range (B + 1) := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hB n p c hn hsq hp hp2 hmin hep hc))
  exact (show a ≤ padicValNat 2 (cap K) by omega).trans (Finset.le_sup (f := fun k => padicValNat 2 (cap k)) hmem)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R3
