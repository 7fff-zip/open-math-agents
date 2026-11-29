import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R3.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R3.H1
-- Credit: @jannces

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R2

/-- One-edge case: the largest element of `S` divides `2^a+1`, and the supplier `r` of
the Mersenne prime `p` divides `2^a+1` (and not `sigma*(c)`). -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → Odd ((1 + p).factorization 2) →
        ordCompl[2] (1 + p) = 1 → 2 ^ ((1 + p).factorization 2) = 1 + p →
        ¬ p ∣ 2 ^ a + 1 →
        (∃! r : ℕ, r ∈ S ∧ p ∣ 1 + r) →
        ∀ r ∈ S, 2 * p - 1 ≤ r → p ∣ 1 + r → (1 + r).factorization p = 1 →
          ordCompl[2] (1 + r) ≠ 1 →
        (∃ m ∈ S, (∀ s ∈ S, s ≤ m) ∧ m ∣ 2 ^ a + 1) →
        ¬ r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
        r ∣ 2 ^ a + 1 →
        (1 + p).factorization 2 ≤ V

/-- Longer-chain case: the largest element of `S` divides `2^a+1`, the supplier `r` divides
neither `2^a+1` nor `sigma*(c)`, so `r` is itself supplied by some `q` in `S` with `q >= 2r-1`. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, 3 ≤ (1 + p).factorization 2 → Odd ((1 + p).factorization 2) →
        ordCompl[2] (1 + p) = 1 → 2 ^ ((1 + p).factorization 2) = 1 + p →
        ¬ p ∣ 2 ^ a + 1 →
        (∃! r : ℕ, r ∈ S ∧ p ∣ 1 + r) →
        ∀ r ∈ S, 2 * p - 1 ≤ r → p ∣ 1 + r → (1 + r).factorization p = 1 →
          ordCompl[2] (1 + r) ≠ 1 →
        (∃ m ∈ S, (∀ s ∈ S, s ≤ m) ∧ m ∣ 2 ^ a + 1) →
        ¬ r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
        ¬ r ∣ 2 ^ a + 1 →
        (∃ q ∈ S, 2 * r - 1 ≤ q ∧ r ∣ 1 + q) →
        (1 + p).factorization 2 ≤ V

lemma u_eq (a c : ℕ) (hc : Odd c) (ha : 1 ≤ a) :
    ∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)
      = (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have h2 : (2 ^ a).primeFactors = {2} := Nat.primeFactors_prime_pow (by omega) Nat.prime_two
  have h2c : ¬ 2 ∣ c := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hc
  have hdisj : Disjoint (2 ^ a).primeFactors c.primeFactors := by
    rw [h2, Finset.disjoint_singleton_left]
    intro h
    exact h2c (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (by positivity) hc0, Finset.prod_union hdisj, h2, Finset.prod_singleton]
  rw [Nat.factorization_mul (by positivity) hc0]
  simp only [Finsupp.add_apply]
  rw [Nat.factorization_eq_zero_of_not_dvd h2c, Nat.Prime.factorization_pow Nat.prime_two]
  simp only [Finsupp.single_eq_same, add_zero]
  rw [add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro x hx
  have : x ≠ 2 := by
    rintro rfl; exact h2c (Nat.dvd_of_mem_primeFactors hx)
  rw [Finsupp.single_eq_of_ne (by omega), zero_add]

lemma two_mul_sub_le (x q : ℕ) (hx : Odd x) (hq : Odd q) (h : x ∣ 1 + q) : 2 * x - 1 ≤ q := by
  obtain ⟨j, hj⟩ := h
  rcases j with _ | _ | j
  · omega
  · simp at hj; subst hj
    obtain ⟨t, rfl⟩ := hq
    obtain ⟨s, hs⟩ := hx
    omega
  · have : x * (j + 1 + 1) ≥ x * 2 := Nat.mul_le_mul_left _ (by omega)
    omega

lemma k_le (p k X : ℕ) (h : 2 ^ k = 1 + p) (hp : p ≤ X) : k ≤ X := by
  have := Nat.lt_two_pow_self (n := k)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3.H1 := by
  intro hH1 hH2
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3.H1
  intro c hc hpow hcard
  obtain ⟨V1, hV1⟩ := hH1 c hc hpow hcard
  obtain ⟨V2, hV2⟩ := hH2 c hc hpow hcard
  refine ⟨max (max V1 V2) (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)), ?_⟩
  intro a S b u ha hS hsub hprime heq p hp hk hodd hcompl hpow2 hndvd huniq hr
  obtain ⟨r, hrS, hr1, hr2, hr3, hr4⟩ := hr
  have hu : u = (2 ^ a + 1) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    u_eq a c hc (by omega)
  have hσpos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hS3 : ∀ q ∈ S, 3 ≤ q := fun q hq => (Finset.mem_Icc.mp (hsub hq)).1
  have hSodd : ∀ q ∈ S, Odd q := fun q hq =>
    (hprime q hq).1.odd_of_ne_two (by have := hS3 q hq; omega)
  have key : ∀ x ∈ S, x ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ∨
      x ∣ 2 ^ a + 1 ∨ ∃ q ∈ S, 2 * x - 1 ≤ q ∧ x ∣ 1 + q := by
    intro x hx
    have hxp := (hprime x hx).1
    have hd : x ∣ u * ∏ q ∈ S, (1 + q) := by
      rw [heq]; exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hx) _
    rw [hu] at hd
    rcases (Nat.Prime.dvd_mul hxp).1 hd with h | h
    · rcases (Nat.Prime.dvd_mul hxp).1 h with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inl h'
    · obtain ⟨q, hq, hxq⟩ := (Prime.dvd_finset_prod_iff hxp.prime _).1 h
      exact Or.inr (Or.inr ⟨q, hq, two_mul_sub_le x q (hSodd x hx) (hSodd q hq) hxq, hxq⟩)
  have hk_of : ∀ x ∈ S, p ≤ x → x ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) →
      (1 + p).factorization 2 ≤
        max (max V1 V2) (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
    intro x hx hpx hxσ
    have h1 := Nat.le_of_dvd hσpos hxσ
    have h2 := k_le p _ _ hpow2 (le_trans hpx h1)
    exact le_max_of_le_right h2
  have hne : S.Nonempty := ⟨p, hp⟩
  have hmS : S.max' hne ∈ S := S.max'_mem hne
  have hmax : ∀ s ∈ S, s ≤ S.max' hne := fun s hs => S.le_max' s hs
  have hp3 := hS3 p hp
  have hpr : p ≤ r := by omega
  rcases key (S.max' hne) hmS with hm | hm | ⟨q, hq, hmq, -⟩
  · exact hk_of _ hmS (hmax p hp) hm
  · by_cases hrσ : r ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
    · exact hk_of r hrS hpr hrσ
    by_cases hr2a : r ∣ 2 ^ a + 1
    · exact le_max_of_le_left (le_max_of_le_left (hV1 a S ha hS hsub hprime heq p hp hk hodd
        hcompl hpow2 hndvd huniq r hrS hr1 hr2 hr3 hr4 ⟨_, hmS, hmax, hm⟩ hrσ hr2a))
    · rcases key r hrS with h | h | h
      · exact absurd h hrσ
      · exact absurd h hr2a
      · exact le_max_of_le_left (le_max_of_le_right (hV2 a S ha hS hsub hprime heq p hp hk hodd
          hcompl hpow2 hndvd huniq r hrS hr1 hr2 hr3 hr4 ⟨_, hmS, hmax, hm⟩ hrσ hr2a h))
  · exfalso
    have := hmax q hq
    have := hS3 _ hmS
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R2
