import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H1.R5 of step Erdos1052.erdos_1052.R4.H1

/-!
# Mersenne vs. Non-Mersenne Simple-Prime Decomposition and Strict Descent (`R4.H1.R5`)

Target `OMA.R_Erdos1052_erdos_1052_R4.H1` asks for a uniform bound `K₁` on the simple odd prime
factors `S₁(n) = {p ∈ n.primeFactors | p ≠ 2 ∧ n.factorization p = 1}` of any unitary perfect
number `n`.

Partitioning `S₁(n)` according to whether `1 + p` is a pure power of `2` yields:
- `S_Mers(n) = {p ∈ S₁(n) | 1 + p = 2 ^ (1 + p).factorization 2}` (simple Mersenne primes), and
- `S_Comp(n) = {p ∈ S₁(n) | 1 + p ≠ 2 ^ (1 + p).factorization 2}` (non-Mersenne simple odd primes).

We prove unconditionally:
1. **Exact partition (`simple_mersenne_comp_partition`)**: `S₁(n) = S_Mers(n) ∪ S_Comp(n)` with
   `Disjoint (S_Mers n) (S_Comp n)`.
2. **Strict halving descent and root escape on `S_Comp(n)` (`comp_simple_strict_descent`,
   `comp_simple_min_escape`)**: for every `p ∈ S_Comp(n)`, the odd cofactor
   `u(p) = (1 + p) / 2 ^ (1 + p).factorization 2` satisfies `3 ≤ u(p)` and carries an odd prime
   factor `r ∈ n.primeFactors.erase 2` with `2 * r ≤ 1 + p` and `r + 2 ≤ p`. Consequently, if
   `S_Comp(n)` is nonempty, its minimum element `p₀ = (S_Comp n).min'` feeds an odd prime `r < p₀`
   that must lie in `S_Mers(n) ∪ R₂(n)` (so `S_Comp(n)` can never stand alone without a Mersenne or
   repeated odd prime anchor).
3. **Multiplicative odd-part divisibility (`comp_odd_parts_dvd_odd_part`)**:
   `(∏ p ∈ S_Comp(n), ((1 + p) / 2 ^ (1 + p).factorization 2)) ∣ n / 2 ^ n.factorization 2`, whence
   `3 ^ (S_Comp n).card ≤ n / 2 ^ n.factorization 2`.

This splits `R4.H1` into:
- `H1`: prime-exponent structure (`((1 + p).factorization 2).Prime`), exponent injectivity, and the
  quadratic 2-adic valuation cap `S_Mers.card * (S_Mers.card + 3) ≤ 2 * (n.factorization 2 + 1)` on
  the simple Mersenne subset `S_Mers(n)`.
- `H2`: uniform bound on `S₁(n).card` equipped with the quadratic Mersenne cap, strict `2 * r ≤ 1 + p`
  (`r + 2 ≤ p`) descent, minimum-element escape into `S_Mers(n) ∪ R₂(n)`, and
  `3 ^ |S_Comp| ≤ n / 2^{v_2(n)}`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R5

open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq prod_ppow_eq)

/-- Prime-exponent structure and quadratic 2-adic valuation ceiling
`k * (k + 3) ≤ 2 * (n.factorization 2 + 1)` on the simple Mersenne prime factors of `n`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    1 ≤ n.factorization 2 ∧
    (∀ p ∈ S_Mers, 2 ≤ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime ∧
      p = 2 ^ (1 + p).factorization 2 - 1) ∧
    Set.InjOn (fun p => (1 + p).factorization 2) (S_Mers : Set ℕ) ∧
    S_Mers.card * (S_Mers.card + 3) ≤ 2 * (n.factorization 2 + 1)

/-- Core: uniform bound on `S₁(n).card` equipped with the Mersenne / non-Mersenne decomposition,
quadratic Mersenne 2-adic cap, strict halving descent `2 * r ≤ 1 + p` (`r + 2 ≤ p`) on `S_Comp(n)`,
minimum-element escape into `S_Mers(n) ∪ R₂(n)`, and `3 ^ |S_Comp| ≤ n / 2^a`. -/
def H2 : Prop :=
  ∃ K₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2)
    let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    let m := n / 2 ^ n.factorization 2
    1 ≤ n.factorization 2 →
    S₁ = S_Mers ∪ S_Comp →
    Disjoint S_Mers S_Comp →
    (∀ p ∈ S_Mers, 2 ≤ (1 + p).factorization 2 ∧ ((1 + p).factorization 2).Prime ∧
      p = 2 ^ (1 + p).factorization 2 - 1) →
    S_Mers.card * (S_Mers.card + 3) ≤ 2 * (n.factorization 2 + 1) →
    (∏ p ∈ S_Comp, ((1 + p) / 2 ^ (1 + p).factorization 2)) ∣ m →
    3 ^ S_Comp.card ≤ m →
    (∀ p ∈ S_Comp,
      3 ≤ (1 + p) / 2 ^ (1 + p).factorization 2 ∧
      ∃ r ∈ n.primeFactors.erase 2, 2 * r ≤ 1 + p ∧ r + 2 ≤ p ∧
        r ∣ (1 + p) / 2 ^ (1 + p).factorization 2) →
    (S_Comp.Nonempty → ∃ r ∈ S_Mers ∪ R₂, ∀ p ∈ S_Comp, 2 * r ≤ 1 + p ∧ r + 2 ≤ p) →
    S₁.card ≤ K₁

lemma two_split_pos {x : ℕ} (hx : x ≠ 0) :
    2 ^ x.factorization 2 * (x / 2 ^ x.factorization 2) = x ∧
    (x / 2 ^ x.factorization 2) % 2 = 1 := by
  have hdvd : 2 ^ x.factorization 2 ∣ x := Nat.ordProj_dvd x 2
  have hnot2 : ¬ 2 ∣ x / 2 ^ x.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hx
  exact ⟨Nat.mul_div_cancel' hdvd, by omega⟩

lemma simple_mersenne_comp_partition (n : ℕ) :
    let S₁ := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2)
    S₁ = S_Mers ∪ S_Comp ∧ Disjoint S_Mers S_Comp := by
  intro S₁ S_Mers S_Comp
  constructor
  · ext p
    simp only [S₁, S_Mers, S_Comp, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hp2, hp1⟩
      by_cases hm : 1 + p = 2 ^ (1 + p).factorization 2
      · exact Or.inl ⟨hp, hp2, hp1, hm⟩
      · exact Or.inr ⟨hp, hp2, hp1, hm⟩
    · rintro (⟨hp, hp2, hp1, _⟩ | ⟨hp, hp2, hp1, _⟩) <;> exact ⟨hp, hp2, hp1⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2

/-- Every non-Mersenne simple odd prime factor `p` has odd cofactor `≥ 3` and feeds an odd prime
factor `r` of `n` satisfying `2 * r ≤ 1 + p` and `r + 2 ≤ p`. -/
lemma comp_simple_strict_descent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp_mem : p ∈ n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2)) :
    3 ≤ (1 + p) / 2 ^ (1 + p).factorization 2 ∧
    ∃ r ∈ n.primeFactors.erase 2, 2 * r ≤ 1 + p ∧ r + 2 ≤ p ∧
      r ∣ (1 + p) / 2 ^ (1 + p).factorization 2 := by
  obtain ⟨hp_pf, hp_ne2, hp_e1, hp_not_m⟩ := Finset.mem_filter.mp hp_mem
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpP.odd_of_ne_two hp_ne2)
  let b := (1 + p).factorization 2
  let u := (1 + p) / 2 ^ b
  obtain ⟨hmul, hu_odd⟩ := two_split_pos (by positivity : 1 + p ≠ 0)
  have hb1 : 1 ≤ b := by
    have h2_dvd : 2 ∣ 1 + p := by omega
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by positivity)).mp h2_dvd
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    apply hp_not_m
    have hm : 2 ^ b * u = 1 + p := hmul
    rw [hu1, mul_one] at hm
    exact hm.symm
  have hu3 : 3 ≤ u := by
    have hodd : u % 2 = 1 := hu_odd
    have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h => by
      rw [h] at hodd; norm_num at hodd
    omega
  refine ⟨hu3, ?_⟩
  let r := u.minFac
  have hrP : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
  have hr_ne2 : r ≠ 2 := by
    intro h2
    have h2u : 2 ∣ u := h2 ▸ hr_dvd_u
    have hodd : u % 2 = 1 := hu_odd
    omega
  have hr_ge3 : 3 ≤ r := by
    have hr2 := hrP.two_le
    omega
  have hr_dvd_1p : r ∣ 1 + p := by
    have hm : 2 ^ b * u = 1 + p := hmul
    rw [← hm]
    exact dvd_mul_of_dvd_right hr_dvd_u (2 ^ b)
  have h1p_dvd_2n : 1 + p ∣ 2 * n := by
    rw [← balance_eq hn, ← pow_one p, ← hp_e1]
    exact Finset.dvd_prod_of_mem _ hp_pf
  have hr_dvd_2n : r ∣ 2 * n := hr_dvd_1p.trans h1p_dvd_2n
  have hr_cop2 : Nat.Coprime r 2 := hrP.coprime_iff_not_dvd.mpr fun h2 =>
    hr_ne2 ((Nat.prime_dvd_prime_iff_eq hrP Nat.prime_two).mp h2)
  have hr_dvd_n : r ∣ n := hr_cop2.dvd_of_dvd_mul_left hr_dvd_2n
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hrP, hr_dvd_n, hn.2.ne'⟩
  have hr_le_u : r ≤ u := Nat.le_of_dvd (by omega) hr_dvd_u
  have h2_le_2b : 2 ^ 1 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
  have h2r_le_1p : 2 * r ≤ 1 + p := by
    have hm : 2 ^ b * u = 1 + p := hmul
    have hprod_le : (2 ^ 1) * r ≤ 2 ^ b * u := Nat.mul_le_mul h2_le_2b hr_le_u
    simpa [hm] using hprod_le
  exact ⟨r, Finset.mem_erase.mpr ⟨hr_ne2, hr_pf⟩, h2r_le_1p, by omega, hr_dvd_u⟩

/-- Minimum-element escape: if `S_Comp(n)` is nonempty, its minimum element feeds a prime in
`S_Mers(n) ∪ R₂(n)` strictly below all of `S_Comp(n)`. -/
lemma comp_simple_min_escape {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S_Mers := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p = 2 ^ (1 + p).factorization 2)
    let S_Comp := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2)
    let R₂ := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)
    S_Comp.Nonempty → ∃ r ∈ S_Mers ∪ R₂, ∀ p ∈ S_Comp, 2 * r ≤ 1 + p ∧ r + 2 ≤ p := by
  intro S_Mers S_Comp R₂ hne
  let p0 := S_Comp.min' hne
  have hp0 : p0 ∈ S_Comp := Finset.min'_mem S_Comp hne
  obtain ⟨_, r, hr_er, h2r_p0, hr2_p0, _⟩ := comp_simple_strict_descent hn hp0
  obtain ⟨hr_ne2, hr_pf⟩ := Finset.mem_erase.mp hr_er
  have hr_not_comp : r ∉ S_Comp := by
    intro hr_c
    have hle : p0 ≤ r := Finset.min'_le S_Comp r hr_c
    omega
  have hr_in : r ∈ S_Mers ∪ R₂ := by
    have hfr_nz : n.factorization r ≠ 0 :=
      Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hr_pf)
    rcases (show n.factorization r = 1 ∨ 2 ≤ n.factorization r by omega) with h1 | h2
    · by_cases hm : 1 + r = 2 ^ (1 + r).factorization 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr_pf, hr_ne2, h1, hm⟩)
      · exact False.elim (hr_not_comp (Finset.mem_filter.mpr ⟨hr_pf, hr_ne2, h1, hm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_pf, hr_ne2, h2⟩)
  refine ⟨r, hr_in, fun p hp => ?_⟩
  have hp0_le : p0 ≤ p := Finset.min'_le S_Comp p hp
  omega

/-- Multiplicative divisibility of non-Mersenne odd cofactors into the odd part of `n`. -/
lemma comp_odd_parts_dvd_odd_part {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S_Comp := n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ 1 + p ≠ 2 ^ (1 + p).factorization 2)
    let m := n / 2 ^ n.factorization 2
    (∏ p ∈ S_Comp, ((1 + p) / 2 ^ (1 + p).factorization 2)) ∣ m ∧
    3 ^ S_Comp.card ≤ m := by
  intro S_Comp m
  obtain ⟨hnm, hm_odd⟩ := two_split_pos hn.2.ne'
  let uOf : ℕ → ℕ := fun p => (1 + p) / 2 ^ (1 + p).factorization 2
  let bOf : ℕ → ℕ := fun p => (1 + p).factorization 2
  have hsub_dvd : (∏ p ∈ S_Comp, (1 + p)) ∣ 2 * n := by
    rw [← balance_eq hn]
    have heq : ∏ p ∈ S_Comp, (1 + p) = ∏ p ∈ S_Comp, (1 + p ^ n.factorization p) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2.2.1, pow_one]
    rw [heq]
    exact Finset.prod_dvd_prod_of_subset S_Comp n.primeFactors _ (Finset.filter_subset _ _)
  have hsplit_eq : ∀ p ∈ S_Comp, 2 ^ bOf p * uOf p = 1 + p :=
    fun p _ => (two_split_pos (by positivity)).1
  have hu_odd_all : ∀ p ∈ S_Comp, uOf p % 2 = 1 :=
    fun p _ => (two_split_pos (by positivity)).2
  have hu_prod_dvd_sub : (∏ p ∈ S_Comp, uOf p) ∣ ∏ p ∈ S_Comp, (1 + p) := by
    refine ⟨∏ p ∈ S_Comp, 2 ^ bOf p, ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [mul_comm, hsplit_eq p hp]
  have h2n_eq : 2 * n = 2 ^ (n.factorization 2 + 1) * m := by
    have hm_eq : 2 ^ n.factorization 2 * m = n := hnm
    calc
      2 * n = 2 * (2 ^ n.factorization 2 * m) := by rw [hm_eq]
      _ = 2 ^ (n.factorization 2 + 1) * m := by rw [pow_succ']; ring
  have hdvd_mul : (∏ p ∈ S_Comp, uOf p) ∣ 2 ^ (n.factorization 2 + 1) * m := by
    rw [← h2n_eq]
    exact hu_prod_dvd_sub.trans hsub_dvd
  have hcop2 : Nat.Coprime (∏ p ∈ S_Comp, uOf p) (2 ^ (n.factorization 2 + 1)) := by
    refine (Nat.Coprime.prod_left fun p hp => ?_).pow_right _
    exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (hu_odd_all p hp))
  have hdvd_m : (∏ p ∈ S_Comp, uOf p) ∣ m := hcop2.dvd_of_dvd_mul_left hdvd_mul
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => by
    have hodd : m % 2 = 1 := hm_odd
    rw [h] at hodd; norm_num at hodd
  have h3_le : 3 ^ S_Comp.card ≤ ∏ p ∈ S_Comp, uOf p := by
    calc
      3 ^ S_Comp.card = ∏ _p ∈ S_Comp, 3 := by simp
      _ ≤ ∏ p ∈ S_Comp, uOf p :=
        Finset.prod_le_prod' fun p hp => (comp_simple_strict_descent hn hp).1
  exact ⟨hdvd_m, h3_le.trans (Nat.le_of_dvd hm_pos hdvd_m)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4.H1 := by
  rintro h1 ⟨K₁, h2⟩
  refine ⟨K₁, fun n hn => ?_⟩
  obtain ⟨ha1, hmers, _, hquad⟩ := h1 n hn
  obtain ⟨hpart, hdisj⟩ := simple_mersenne_comp_partition n
  obtain ⟨hdvd_m, h3_pow⟩ := comp_odd_parts_dvd_odd_part hn
  exact h2 n hn ha1 hpart hdisj hmers hquad hdvd_m h3_pow
    (fun p hp => comp_simple_strict_descent hn hp)
    (comp_simple_min_escape hn)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R5
