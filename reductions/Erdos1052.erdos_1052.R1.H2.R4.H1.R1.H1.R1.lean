import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1

/-! At a fixed valuation level, assign an odd prime divisor to each successor
except the possible power of two. A matching bounds the number of distinct
assigned primes. The unitary product formula bounds each fiber by the exponent
of its assigned prime in the unitary perfect number.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R1

/-- Bound a family of level-k primes whose successors have distinct
odd prime divisors, one assigned to each successor. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ (T : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f T →
      (∀ p ∈ T, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = k ∧ (f p).Prime ∧ f p ≠ 2 ∧ f p ∣ 1 + p) →
      T.card ≤ M

/-- Bound the number of level-k successors divisible by a single repeated
odd prime factor of n, uniformly in that factor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ q : ℕ, q.Prime → q ≠ 2 → 2 ≤ n.factorization q →
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        (1 + p).factorization 2 = k ∧ q ∣ 1 + p)).card ≤ B

/-- Each incident successor uses at least one copy of q in the product
formula. In particular, two incidences force q to be repeated in n. -/
private theorem card_le_exponent {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (T : Finset ℕ) (hT : T ⊆ n.primeFactors)
    (hd : ∀ p ∈ T, n.factorization p = 1 ∧ q ∣ 1 + p) :
    T.card ≤ n.factorization q := by
  have hprod : q ^ T.card ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.prod_const]
    apply dvd_trans _ (Finset.prod_dvd_prod_of_subset _ _ _ hT)
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨he, hqdiv⟩ := hd p hp
    simpa [he] using hqdiv
  have hle := (hq.pow_dvd_iff_le_factorization (mul_ne_zero two_ne_zero hn.2.ne')).mp hprod
  simpa [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne',
    Nat.prime_two.factorization, Finsupp.single_apply, Ne.symm hq2] using hle

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1.H1 := by
  classical
  intro hmatch hrepeat k
  obtain ⟨M, hM⟩ := hmatch k
  obtain ⟨B, hB⟩ := hrepeat k
  refine ⟨max 1 B * M + 1, ?_⟩
  intro n hn hns
  let S := (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).filter
    (fun p => (1 + p).factorization 2 = k)
  change S.card ≤ _
  have hS (p : ℕ) (hp : p ∈ S) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 ∧ (1 + p).factorization 2 = k := by
    obtain ⟨hp', hk⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpf, hne, he⟩ := Finset.mem_filter.mp hp'
    exact ⟨hpf, hne, he, hk⟩
  -- At most one successor at this level is a pure power of two.
  let T := S.erase (2 ^ k - 1)
  have hTS : T ⊆ S := Finset.erase_subset _ _
  let c := fun p : ℕ => (1 + p) / 2 ^ (1 + p).factorization 2
  let f := fun p : ℕ => (c p).minFac
  have hf (p : ℕ) (hp : p ∈ T) : (f p).Prime ∧ f p ≠ 2 ∧ f p ∣ 1 + p := by
    have hk := (hS p (hTS hp)).2.2.2
    have hc : c p ≠ 1 := by
      intro h
      have he := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      change 2 ^ (1 + p).factorization 2 * c p = 1 + p at he
      rw [hk, h, mul_one] at he
      exact (Finset.mem_erase.mp hp).1 (by omega)
    have hd : f p ∣ c p := Nat.minFac_dvd _
    refine ⟨Nat.minFac_prime hc, ?_, hd.trans (Nat.ordCompl_dvd _ _)⟩
    intro h
    rw [h] at hd
    exact Nat.not_dvd_ordCompl Nat.prime_two (by positivity : 1 + p ≠ 0) hd
  have himage : (T.image f).card ≤ M := by
    obtain ⟨U, hUT, hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
      (T : Set ℕ) (T.image f) (by simpa using (T : Set ℕ).surjOn_image f)
    rw [← himg, Finset.card_image_of_injOn hinj]
    apply hM n hn hns U f hinj
    intro p hp
    have hpt := hUT hp
    obtain ⟨hpf, hne, he, hk⟩ := hS p (hTS hpt)
    exact ⟨hpf, hne, he, hk, hf p hpt⟩
  have htotal : T.card ≤ max 1 B * (T.image f).card := by
    apply Finset.card_le_mul_card_image
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hqprime, hqodd, _⟩ := hf p hp
    let F := T.filter (fun r => f r = f p)
    change F.card ≤ _
    have hF (r : ℕ) (hr : r ∈ F) : r ∈ n.primeFactors ∧ r ≠ 2 ∧
        n.factorization r = 1 ∧ (1 + r).factorization 2 = k ∧ f p ∣ 1 + r := by
      obtain ⟨hrt, heq⟩ := Finset.mem_filter.mp hr
      obtain ⟨hpf, hne, he, hk⟩ := hS r (hTS hrt)
      exact ⟨hpf, hne, he, hk, heq ▸ (hf r hrt).2.2⟩
    by_cases hrep : 2 ≤ n.factorization (f p)
    · apply le_trans _ (le_max_right 1 B)
      apply le_trans _ (hB n hn hns (f p) hqprime hqodd hrep)
      exact Finset.card_le_card fun r hr => Finset.mem_filter.mpr (hF r hr)
    · have hle := card_le_exponent hn hqprime hqodd F (fun r hr => (hF r hr).1)
          (fun r hr => ⟨(hF r hr).2.2.1, (hF r hr).2.2.2.2⟩)
      omega
  have hT := htotal.trans (Nat.mul_le_mul_left _ himage)
  have hcard := Finset.card_erase_add_one (s := S) (a := 2 ^ k - 1)
  by_cases hp : 2 ^ k - 1 ∈ S
  · have he : T.card + 1 = S.card := hcard hp
    omega
  · simpa [T, Finset.erase_eq_of_notMem hp] using hT.trans (Nat.le_succ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H1_R1_H1_R1
