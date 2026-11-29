import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4

/-!
Suppose the odd part of 1 + q is the product of two distinct support primes
p and r. For each child x, the balance equation bounds its shifted odd part
by divisibility into c times the squarefree support product. If all its
support divisors are at most K and its exponent of two is at most K, then
1 + x is at most 2^K times c times the product of the integers from 1 to K.
The three hypotheses control the two possible witnesses to exceeding this
bound across the two children. A support prime can witness at most one child.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1

/-- Bound the smaller power-of-two exponent in the two child shifts. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      1 + q = 2 ^ (1 + q).factorization 2 * (p * r) →
      min ((1 + p).factorization 2) ((1 + r).factorization 2) ≤ K

/-- Bound a power-of-two exponent against an odd support divisor on the opposite branch. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      1 + q = 2 ^ (1 + q).factorization 2 * (p * r) →
      ∀ w ∈ S, w ∣ ordCompl[2] (1 + r) →
      min ((1 + p).factorization 2) w ≤ K

/-- Bound the smaller of two distinct support primes one generation below the fork. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ s ∈ b.primeFactors, (1 + s ^ b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬ s ∣ b) →
      u * (∏ s ∈ S, (1 + s)) = (2 * b) * ∏ s ∈ S, s →
      ∀ q ∈ S, ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      1 + q = 2 ^ (1 + q).factorization 2 * (p * r) →
      ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      v ∣ ordCompl[2] (1 + p) → w ∣ ordCompl[2] (1 + r) → min v w ≤ K

/-- If large support primes miss the odd part of a shift, it divides the fixed
core times the product of the small support primes, each used just once. -/
lemma large_shift {c K x : ℕ} {S : Finset ℕ}
    (hc : 0 < c) (hS : ∀ t ∈ S, t.Prime)
    (hd : ordCompl[2] (1 + x) ∣ c * ∏ t ∈ S, t)
    (hx : 2 ^ K * (c * ∏ t ∈ Finset.Icc 1 K, t) < x) :
    K < (1 + x).factorization 2 ∨ ∃ t ∈ S, K < t ∧ t ∣ ordCompl[2] (1 + x) := by
  by_contra! h
  let A := S.filter (· ≤ K)
  let T := S.filter (fun t => ¬ t ≤ K)
  have splitProd : (∏ t ∈ A, t) * (∏ t ∈ T, t) = ∏ t ∈ S, t :=
    Finset.prod_filter_mul_prod_filter_not S _ _
  have cop : (ordCompl[2] (1 + x)).Coprime (∏ t ∈ T, t) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro t ht
    obtain ⟨htS, htK⟩ := Finset.mem_filter.mp ht
    exact ((hS t htS).coprime_iff_not_dvd.mpr (h.2 t htS (by omega))).symm
  rw [← splitProd, ← mul_assoc] at hd
  have sub : A ⊆ Finset.Icc 1 K := by
    intro t ht
    obtain ⟨htS, htK⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_Icc.mpr ⟨(hS t htS).pos, htK⟩
  have small := Finset.prod_dvd_prod_of_subset A (Finset.Icc 1 K) (fun t => t) sub
  have pos : 0 < c * ∏ t ∈ Finset.Icc 1 K, t :=
    Nat.mul_pos hc (Finset.prod_pos fun t ht => (Finset.mem_Icc.mp ht).1)
  have oddBound := Nat.le_of_dvd pos
    ((cop.dvd_of_dvd_mul_right hd).trans (Nat.mul_dvd_mul_left c small))
  have bound := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h.1) oddBound
  rw [Nat.ordProj_mul_ordCompl_eq_self] at bound
  omega

/-- A support prime cannot occur below both children. Two occurrences would
place its square on the demand side while the support supplies it only once. -/
lemma distinct_divisors {c p r v : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime) (hp : p ∈ S) (hr : r ∈ S) (hne : p ≠ r)
    (hv : v ∈ S) (hnc : ¬ v ∣ c)
    (hd : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ t ∈ S, t)
    (hvp : v ∣ ordCompl[2] (1 + p)) (hvr : v ∣ ordCompl[2] (1 + r)) : False := by
  have hr' := Finset.mem_erase.mpr ⟨hne.symm, hr⟩
  have pair : ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣
      ∏ t ∈ S, ordCompl[2] (1 + t) := by
    rw [← Finset.mul_prod_erase S _ hp, ← Finset.mul_prod_erase (S.erase p) _ hr',
      ← mul_assoc]
    exact dvd_mul_right _ _
  exact hnc (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4.dvd_c_of_sq_dvd_c_mul_prod
    hS (hS v hv) ((Nat.mul_dvd_mul hvp hvr).trans (pair.trans hd)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4.H1 := by
  intro h₁ h₂ h₃ c hc hpow
  obtain ⟨K₁, h₁⟩ := h₁ c hc hpow
  obtain ⟨K₂, h₂⟩ := h₂ c hc hpow
  obtain ⟨K₃, h₃⟩ := h₃ c hc hpow
  let K := max K₁ (max K₂ K₃)
  have hK₁ : K₁ ≤ K := le_max_left _ _
  have hK₂ : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK₃ : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let B := 2 ^ K * (c * ∏ t ∈ Finset.Icc 1 K, t)
  refine ⟨B, ?_⟩
  intro a S b u ha hcard hsub hS heq q hq p r hp hr hne _ _ _ _ _ hshift
  have primes : ∀ s ∈ S, s.Prime := fun s hs => (hS s hs).1
  have hd : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ t ∈ S, t :=
    (dvd_mul_left _ (2 ^ a + 1)).trans
      (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq)
  by_contra! hlarge
  have witness (x : ℕ) (hmem : x ∈ S) (hx : B < x) :=
    large_shift hc.pos primes
      ((Finset.dvd_prod_of_mem (fun t => ordCompl[2] (1 + t)) hmem).trans hd) hx
  specialize h₁ a S ha hcard hsub hS heq q hq p hp r hr hne hshift
  specialize h₂ a S ha hcard hsub hS heq q hq
  specialize h₃ a S ha hcard hsub hS heq q hq p hp r hr hne hshift
  rcases witness p hp (lt_of_lt_of_le hlarge (min_le_left _ _)) with highP | ⟨v, hv, highV, hvp⟩
  · rcases witness r hr (lt_of_lt_of_le hlarge (min_le_right _ _)) with highR | ⟨w, hw, highW, hwr⟩
    · omega
    · have := h₂ p hp r hr hne hshift w hw hwr
      omega
  · rcases witness r hr (lt_of_lt_of_le hlarge (min_le_right _ _)) with highR | ⟨w, hw, highW, hwr⟩
    · have := h₂ r hr p hp hne.symm (by simpa only [mul_comm r p] using hshift) v hv hvp
      omega
    · have hvw : v ≠ w := by
        rintro rfl
        exact distinct_divisors primes hp hr hne hv
          (fun h => (hS v hv).2 (dvd_mul_of_dvd_right h _)) hd hvp hwr
      have := h₃ v hv w hw hvw hvp hwr
      omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R4_H1_R1
