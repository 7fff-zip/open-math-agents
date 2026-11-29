import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4

/-!
Among the simple odd prime factors of a unitary perfect number, draw an edge from
`p` to `q` when `p ∣ q + 1`. Every edge increases the prime, and the unitary
balance equation gives each vertex at most one outgoing edge. A bottom endpoint
and a number of upward steps therefore specify at most one vertex. Bounds on
the number of bottom endpoints and on chain length give a bound on all vertices.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3

/-- Count the simple odd primes whose successor has no simple odd prime divisor of n. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (S.filter (fun q => ∀ p ∈ S, ¬ p ∣ q + 1)).card ≤ L

/-- Bound the length of one divisibility chain among the simple odd primes of n. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ (c : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, c i ∈ S) →
      (∀ i < k, c i ∣ c (i + 1) + 1) → k ≤ D

lemma lt_of_edge {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (h : p ∣ q + 1) : p < q := by
  obtain ⟨a, ha⟩ := hq.odd_of_ne_two hq2
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm)
  have heven : 2 ∣ q + 1 := ⟨a + 1, by omega⟩
  have hle := Nat.le_of_dvd (Nat.succ_pos q) (hcop.mul_dvd_of_dvd_of_dvd heven h)
  have := hp.one_lt
  omega

/-- Two distinct components contributing p would force p squared to divide 2n. -/
lemma edge_unique {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hep : n.factorization p = 1)
    (hq : q ∈ n.primeFactors) (heq : n.factorization q = 1) (hdq : p ∣ q + 1)
    (hr : r ∈ n.primeFactors) (her : n.factorization r = 1) (hdr : p ∣ r + 1) :
    q = r := by
  by_contra hne
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hq
    · rwa [Finset.mem_singleton.mp ht]
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn] at hd
  simp [hne, heq, her, Nat.add_comm 1] at hd
  have hsq : p ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (mul_dvd_mul hdq hdr).trans hd
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hval := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hprime.ne_zero)
    (mul_ne_zero (by decide) hn.2.ne')).mpr hsq p
  simp [Nat.Prime.factorization_pow hprime, Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Nat.prime_two.factorization, hp2, hep] at hval

/-- Every vertex is reached from a bottom endpoint by iterating the unique upward edge. -/
lemma cover_by_chains (S : Finset ℕ) (f : ℕ → ℕ)
    (hup : ∀ p ∈ S, ∀ q ∈ S, p ∣ q + 1 → p < q ∧ f p = q) :
    ∀ q ∈ S, ∃ a ∈ S.filter (fun t => ∀ p ∈ S, ¬ p ∣ t + 1), ∃ k : ℕ,
      f^[k] a = q ∧ (∀ i ≤ k, f^[i] a ∈ S) ∧
        (∀ i < k, f^[i] a ∣ f^[i + 1] a + 1) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases hend : ∀ p ∈ S, ¬ p ∣ q + 1
    · exact ⟨q, Finset.mem_filter.mpr ⟨hq, hend⟩, 0, rfl, by simpa using hq, by simp⟩
    push Not at hend
    obtain ⟨p, hp, hd⟩ := hend
    obtain ⟨hlt, hnext⟩ := hup p hp q hq hd
    obtain ⟨a, ha, k, hk, hmem, hdiv⟩ := ih p hlt hp
    have hlast : f^[k + 1] a = q := by rw [Function.iterate_succ_apply', hk, hnext]
    refine ⟨a, ha, k + 1, hlast, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact hmem i (by omega)
      · rwa [hlast]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact hdiv i hi
      · rwa [hk, hlast]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H2 := by
  classical
  rintro ⟨L, hL⟩ ⟨D, hD⟩
  refine ⟨0, L * (D + 1), ?_⟩
  intro n hn _ _ _
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let A := S.filter (fun q => ∀ p ∈ S, ¬ p ∣ q + 1)
  let f := fun p : ℕ => if h : ∃ q ∈ S, p ∣ q + 1 then h.choose else p
  have hup : ∀ p ∈ S, ∀ q ∈ S, p ∣ q + 1 → p < q ∧ f p = q := by
    intro p hp q hq hd
    have hex : ∃ r ∈ S, p ∣ r + 1 := ⟨q, hq, hd⟩
    have hchoice := hex.choose_spec
    obtain ⟨hpm, hp2, hep⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqm, hq2, heq⟩ := Finset.mem_filter.mp hq
    refine ⟨lt_of_edge (Nat.prime_of_mem_primeFactors hpm) hp2
      (Nat.prime_of_mem_primeFactors hqm) hq2 hd, ?_⟩
    simp only [f, dif_pos hex]
    obtain ⟨hrm, _, her⟩ := Finset.mem_filter.mp hchoice.1
    exact edge_unique hn hpm hp2 hep hrm her hchoice.2 hqm heq hd
  have hsub : S ⊆ (A ×ˢ Finset.range (D + 1)).image (fun z => f^[z.2] z.1) := by
    intro q hq
    obtain ⟨a, ha, k, hk, hmem, hdiv⟩ := cover_by_chains S f hup q hq
    have hle := hD n hn (fun i => f^[i] a) k hmem hdiv
    exact Finset.mem_image.mpr ⟨(a, k),
      Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩, hk⟩
  have hA : A.card ≤ L := hL n hn
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_product, Finset.card_range] at hcard
  simpa [S] using hcard.trans (Nat.mul_le_mul_right (D + 1) hA)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R3
