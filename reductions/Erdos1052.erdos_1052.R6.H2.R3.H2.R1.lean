import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R3
import Mathlib

/-!
# Finiteness via the 3-adic budget and the remaining prime factors

The parent bounds the number of primes with shifted prime powers divisible by 3
by the exponent of 3. Once that exponent is bounded, the remaining primes
apart from 2 and 3 fall into two classes. Repeated prime powers have reciprocal
size at most `1 / p²`, while simple primes must be congruent to 1 modulo 3.
Bounds for these classes give bounded support size, and fixed-support-size
finiteness follows by peeling the least prime power from the reciprocal product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1

open scoped BigOperators

-- The fixed-rank finiteness argument is adapted from the repository proof of
-- R3.H2.R2.H1. It uses only the product identity and finite reciprocal products.

private lemma finite_finsets_prod_one_add_inv (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧ ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      set m := T.min' hne with hm
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos q hq
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact absurd (hN m (by omega)) (not_lt.mpr hle)
      · rw [Finset.card_erase_of_mem hmT, hcard]; rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have h1 : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        Finset.one_le_prod fun q hq => by
          have : (0 : ℝ) ≤ (q : ℝ)⁻¹ := by positivity
          linarith
      have h2 : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by nlinarith
      rw [hsplit, hprod] at this
      exact hr this

-- Subbarao-Warren 1966, Theorem 4: for each fixed k, only finitely many unitary perfect
-- numbers have exactly k distinct prime factors.
private lemma finite_card_primeFactors (k : ℕ) :
    {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}.Finite := by
  refine ((finite_finsets_prod_one_add_inv k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨h, hk⟩
  have hs := OMA.R_Erdos1052_erdos_1052_R6_H2_R3.upc_formula h
  have hn0 : n ≠ 0 := h.2.ne'
  have hexp : ∀ p ∈ n.primeFactors, 0 < n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hp)
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) n.primeFactors := by
    intro p hp p' hp' heq
    have e1 := Nat.primeFactors_prime_pow (hexp p hp).ne' (Nat.prime_of_mem_primeFactors hp)
    have e2 := Nat.primeFactors_prime_pow (hexp p' hp').ne' (Nat.prime_of_mem_primeFactors hp')
    simp only at heq
    rw [heq, e2] at e1
    exact (Finset.singleton_inj.mp e1).symm
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hR : ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) = n := by exact_mod_cast hself
  have hS : ∏ p ∈ n.primeFactors, ((1 : ℝ) + (p : ℝ) ^ n.factorization p) = 2 * n := by
    exact_mod_cast hs
  have hn0' : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have : ∀ p ∈ n.primeFactors, (1 + (((p ^ n.factorization p : ℕ)) : ℝ)⁻¹) =
        ((1 : ℝ) + (p : ℝ) ^ n.factorization p) / ((p : ℝ) ^ n.factorization p) := by
      intro p hp
      have : (0 : ℝ) < (p : ℝ) ^ n.factorization p := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib, hS, hR]
    field_simp
  · show ∏ q ∈ n.primeFactors.image (fun p => p ^ n.factorization p), q = n
    rw [Finset.prod_image hinj, hself]

/-- Bound the total 3-adic contribution of the shifted prime powers. The parent
conservation law identifies this budget with the exponent of 3. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B

/-- At any fixed 3-adic budget, bound the number of repeated odd primes
other than 3 whose shifted powers contribute nothing to the budget. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ R : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    (((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R

/-- With bounded 3-adic budget and bounded repeated part, bound the simple
primes congruent to 1 modulo 3. Their shifted powers contribute no factor of 3. -/
def H3 : Prop :=
  ∀ B R : ℕ, ∃ S : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    5 ≤ n.primeFactors.card → n.factorization 3 ≤ B →
    (((n.primeFactors.erase 2).erase 3).filter (fun p =>
      1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))).card ≤ R →
    (n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)).card ≤ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R6_H2_R3.H2 := by
  rintro ⟨B, hB⟩ hRepeated hSimple
  obtain ⟨R, hR⟩ := hRepeated B
  obtain ⟨S, hS⟩ := hSimple B R
  let K := B + R + S + 2
  refine (Set.Finite.biUnion (s := (↑(Finset.range (K + 1)) : Set ℕ))
    (Finset.range (K + 1)).finite_toSet (fun k _ => finite_card_primeFactors k)).subset ?_
  rintro n ⟨hn, h3, h5, _, _, _, _, hCap⟩
  have hBudget := hB n hn h3 h5
  have hRep := hR n hn h3 h5 hBudget
  have hSim := hS n hn h3 h5 hBudget hRep
  let repeated := ((n.primeFactors.erase 2).erase 3).filter (fun p =>
    1 < n.factorization p ∧ ¬ (p % 3 = 2 ∧ Odd (n.factorization p)))
  let simple := n.primeFactors.filter (fun p => p % 3 = 1 ∧ n.factorization p = 1)
  let contributors := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
  have hcover : n.primeFactors ⊆ ({2, 3} : Finset ℕ) ∪ (repeated ∪ (simple ∪ contributors)) := by
    intro p hp
    by_cases hp2 : p = 2
    · simp [hp2]
    by_cases hp3 : p = 3
    · simp [hp3]
    apply Finset.mem_union_right
    by_cases hc : p % 3 = 2 ∧ Odd (n.factorization p)
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hc⟩))
    by_cases he : 1 < n.factorization p
    · have hpErase : p ∈ (n.primeFactors.erase 2).erase 3 :=
        Finset.mem_erase.mpr ⟨hp3, Finset.mem_erase.mpr ⟨hp2, hp⟩⟩
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpErase, he, hc⟩)
    have he1 : n.factorization p = 1 := by
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
        hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hmod : p % 3 ≠ 0 := by
      intro hz
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp
        (Nat.dvd_of_mod_eq_zero hz)).symm
    have hmod2 : p % 3 ≠ 2 := fun h => hc ⟨h, he1 ▸ odd_one⟩
    have hmod1 : p % 3 = 1 := by omega
    exact Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨hp, hmod1, he1⟩))
  have hcard : n.primeFactors.card ≤ K := by
    have hRepCard : repeated.card ≤ R := hRep
    have hSimCard : simple.card ≤ S := hSim
    have hConCard : contributors.card ≤ B := hCap.trans hBudget
    calc
      n.primeFactors.card ≤ (({2, 3} : Finset ℕ) ∪ (repeated ∪ (simple ∪ contributors))).card :=
        Finset.card_le_card hcover
      _ ≤ ({2, 3} : Finset ℕ).card + (repeated ∪ (simple ∪ contributors)).card :=
        Finset.card_union_le _ _
      _ ≤ 2 + (repeated.card + (simple.card + contributors.card)) := by
        have hInner := Finset.card_union_le simple contributors
        have hOuter := Finset.card_union_le repeated (simple ∪ contributors)
        have hTwo : ({2, 3} : Finset ℕ).card = 2 := by decide
        omega
      _ ≤ K := by dsimp [K]; omega
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card, by simpa using Nat.lt_succ_of_le hcard, hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R3_H2_R1
