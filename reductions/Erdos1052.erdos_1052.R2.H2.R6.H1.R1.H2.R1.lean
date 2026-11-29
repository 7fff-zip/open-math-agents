import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1

/-! A residue-one prime can divide only one shift in a completion. Following
these unique upward links, we count all internal vertices by the number
of possible starting vertices times the maximum length of a chain.
The fixed-core valuation argument for the exceptional starts is adapted
from the parent reduction. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1 (shift_count)

/-- Shifts with a residue-one Mersenne prime immediately below them. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧
        r + 1 = 2 ^ (r + 1).log2 ∧ r ∣ p + 1)).card ≤ K

/-- The number of links in any one ascending residue-one divisibility chain. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    3 ∣ U → 1 / 100 < (∑ d ∈ c.divisors.filter (fun d => 1 < d), 1 / (d : ℚ)) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∀ (n : ℕ) (x : ℕ → ℕ), (∀ i ≤ n, x i ∈ S ∧ x i % 3 = 1) →
        (∀ i < n, x i ∣ x (i + 1) + 1) → n ≤ K

section

private lemma count_chains (V Q B : Finset ℕ) (f : ℕ → ℕ) (L : ℕ)
    (hV : Q ⊆ V)
    (step : ∀ p ∈ Q, p ∈ B ∨ ∃ r ∈ Q, r < p ∧ f r = p ∧ r ∣ p + 1)
    (bound : ∀ (n : ℕ) (x : ℕ → ℕ), (∀ i ≤ n, x i ∈ V) →
      (∀ i < n, x i ∣ x (i + 1) + 1) → n ≤ L) :
    Q.card ≤ (L + 1) * B.card := by
  classical
  have path (p : ℕ) : p ∈ Q → ∃ b ∈ B, ∃ n : ℕ,
      f^[n] b = p ∧ (∀ i ≤ n, f^[i] b ∈ V) ∧
      (∀ i < n, f^[i] b ∣ f^[i + 1] b + 1) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      rcases step p hp with hb | ⟨r, hr, hlt, hfp, hd⟩
      · exact ⟨p, hb, 0, rfl, fun i hi => by
          have : i = 0 := by omega
          simpa [this] using hV hp, fun i hi => by omega⟩
      obtain ⟨b, hb, n, hn, hv, he⟩ := ih r hlt hr
      have hlast : f^[n + 1] b = p := by rw [Function.iterate_succ_apply', hn, hfp]
      refine ⟨b, hb, n + 1, hlast, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_or_eq_of_le hi with h | rfl
        · exact hv i (by omega)
        · exact hlast ▸ hV hp
      · intro i hi
        by_cases h : i < n
        · exact he i h
        · have : i = n := by omega
          simpa only [this, hn, hlast] using hd
  let row (i : ℕ) := B.image (f^[i])
  have cover : Q ⊆ (Finset.range (L + 1)).biUnion row := by
    intro p hp
    obtain ⟨b, hb, n, hn, hv, he⟩ := path p hp
    have h := bound n (fun i => f^[i] b) hv he
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨b, hb, hn⟩⟩
  exact (Finset.card_le_card cover).trans (by
    simpa using Finset.card_biUnion_le_card_mul (Finset.range (L + 1)) row B.card
      (fun _ _ => Finset.card_image_le))

private lemma terminal_bound {a c u : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    ∃ T : Finset ℕ, T.card ≤ (c.primeFactors.card + (c + 1)) * c ∧
      ∀ p ∈ S, p + 1 ≠ 2 ^ (p + 1).log2 →
        (¬ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1) → p ∈ T := by
  classical
  let B := S.filter (fun p => p % 3 ≠ 1)
  let F := fun r : ℕ => S.filter (fun p => r ∣ p + 1)
  have budget (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) :=
    shift_count hc.pos.ne' (fun p h => (hp p h).1) hr h2 E
  have cap (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) : (F r).card ≤ c := by
    have h := budget r hr h2
    have := Nat.factorization_lt r hc.pos.ne'
    change (S.filter _).card ≤ c
    split_ifs at h <;> omega
  have hB : B.card ≤ c + 1 := by
    have sub : B ⊆ insert 3 (F 3) := by
      intro p h
      obtain ⟨hS, hmod⟩ := Finset.mem_filter.mp h
      by_cases hd : 3 ∣ p
      · exact Finset.mem_insert.mpr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p hS).1).mp hd).symm)
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS, by omega⟩)
    exact (Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (by have := cap 3 Nat.prime_three (by decide); omega))
  let R := c.primeFactors ∪ B
  have countF : (R.biUnion F).card ≤ (c.primeFactors.card + (c + 1)) * c := by
    apply (Finset.card_biUnion_le_card_mul R F c ?_).trans
    · exact Nat.mul_le_mul_right _ ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hB _))
    · intro r hr
      rcases Finset.mem_union.mp hr with h | h
      · apply cap r (Nat.prime_of_mem_primeFactors h)
        rintro rfl
        exact hc.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
      · have hs := (Finset.mem_filter.mp h).1
        apply cap r (hp r hs).1
        rintro rfl
        exact (hp 2 hs).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  refine ⟨R.biUnion F, countF, ?_⟩
  intro p hS hP hterm
  obtain ⟨k, m, hodd, he⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p + 1 ≠ 0)
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at he
    exact hP (by rw [he, Nat.log2_two_pow])
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hm1
  have hr2 : r ≠ 2 := fun e => hodd.not_two_dvd_nat (e ▸ hd)
  have hdr : r ∣ p + 1 := he ▸ dvd_mul_of_dvd_right hd _
  have hF : p ∈ F r := Finset.mem_filter.mpr ⟨hS, hdr⟩
  have hsupply : r ∈ c.primeFactors ∨ r ∈ S := by
    by_contra! hn
    have h := budget r hr hr2
    have hnd : ¬ r ∣ c := fun d => hn.1 (Nat.mem_primeFactors.mpr ⟨hr, d, hc.pos.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, if_neg hn.2] at h
    have hpos := Finset.card_pos.mpr ⟨p, hF⟩
    change 0 < (S.filter _).card at hpos
    omega
  rcases hsupply with h | h
  · exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_left _ h, hF⟩
  · have hn : r % 3 ≠ 1 := fun h1 => hterm ⟨r, h, h1, hdr⟩
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h, hn⟩), hF⟩

private lemma unique_shift {a c u r p : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (hp : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (E : u * (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * ∏ q ∈ S, q)
    (hr : r ∈ S) (hpS : p ∈ S) (hd : r ∣ p + 1) :
    (S.filter (fun q => r ∣ q + 1)).sup id = p := by
  let F := S.filter (fun q => r ∣ q + 1)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact (hp 2 hr).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have hcap := shift_count hc.pos.ne' (fun q h => (hp q h).1) (hp r hr).1 hr2 E
  have hnd : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, if_pos hr, zero_add] at hcap
  have hmem : p ∈ F := Finset.mem_filter.mpr ⟨hpS, hd⟩
  have hsingle : F = {p} := by
    apply Finset.Subset.antisymm
    · intro q hq
      exact Finset.mem_singleton.mpr (Finset.card_le_one.mp hcap q hq p hmem)
    · simpa using hmem
  change F.sup id = p
  simp [hsingle]

end

/-- The Mersenne count from the parent reduction suffices for the first estimate. -/
theorem mersenne_shifts_of_mersenne_primes :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.H1 → H1 := by
  intro h c hc hpow U hthree hmass
  obtain ⟨M, hm⟩ := h c hc hpow hthree hmass
  refine ⟨M, ?_⟩
  intro a S ha hs hp E
  let P := S.filter (fun r => r % 3 = 1 ∧ r + 1 = 2 ^ (r + 1).log2)
  let f (r : ℕ) := (S.filter (fun p => r ∣ p + 1)).sup id
  apply (Finset.card_le_card (t := P.image f) ?_).trans
    (Finset.card_image_le.trans (hm a S ha hs hp E))
  intro p hmem
  obtain ⟨hpS, _, r, hrS, hr1, hmer, hd⟩ := Finset.mem_filter.mp hmem
  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrS, hr1, hmer⟩,
    unique_shift hc (by omega : 0 < a) hp E hrS hpS hd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1.H2 := by
  classical
  intro mersenne chains c hc hpow U hthree hmass
  obtain ⟨M, hm⟩ := mersenne c hc hpow hthree hmass
  obtain ⟨L, hl⟩ := chains c hc hpow hthree hmass
  refine ⟨(L + 1) * (M + (c.primeFactors.card + (c + 1)) * c), ?_⟩
  intro a S ha hs hp E
  let V := S.filter (fun p => p % 3 = 1)
  let Q := S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧ r ∣ p + 1)
  let P := S.filter (fun p => p % 3 = 1 ∧ ∃ r ∈ S, r % 3 = 1 ∧
    r + 1 = 2 ^ (r + 1).log2 ∧ r ∣ p + 1)
  have hP : P.card ≤ M := hm a S ha hs hp E
  obtain ⟨T, hT, terminal⟩ := terminal_bound hc (by omega : 0 < a) hp E
  let f (r : ℕ) := (S.filter (fun p => r ∣ p + 1)).sup id
  let B := P ∪ T.image f
  have hB : B.card ≤ M + (c.primeFactors.card + (c + 1)) * c :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hP (Finset.card_image_le.trans hT))
  have step (p : ℕ) (hpQ : p ∈ Q) :
      p ∈ B ∨ ∃ r ∈ Q, r < p ∧ f r = p ∧ r ∣ p + 1 := by
    obtain ⟨hpS, hp1, r, hrS, hr1, hd⟩ := Finset.mem_filter.mp hpQ
    have he : f r = p := unique_shift hc (by omega : 0 < a) hp E hrS hpS hd
    by_cases hrQ : r ∈ Q
    · have hle := Nat.le_of_dvd (by omega : 0 < p + 1) hd
      have hne : r ≠ p := by
        rintro rfl
        have hone : r ∣ 1 := (Nat.dvd_add_right (dvd_refl r)).mp hd
        have := Nat.le_of_dvd Nat.one_pos hone
        have := (hp r hrS).1.two_le
        omega
      exact Or.inr ⟨r, hrQ, by omega, he, hd⟩
    left
    by_cases hmer : r + 1 = 2 ^ (r + 1).log2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, hp1, r, hrS, hr1, hmer, hd⟩)
    · have ht := terminal r hrS hmer (fun h => hrQ (Finset.mem_filter.mpr ⟨hrS, hr1, h⟩))
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, ht, he⟩)
  exact (count_chains V Q B f L (fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2.1⟩) step
    (fun n x hx => hl a S ha hs hp E n x (fun i hi => Finset.mem_filter.mp (hx i hi)))).trans
    (Nat.mul_le_mul_left _ hB)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H1_R1_H2_R1
