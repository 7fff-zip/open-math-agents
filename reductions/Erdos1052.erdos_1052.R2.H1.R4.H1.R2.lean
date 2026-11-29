import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4

/-!
For an even exponent, write the prime power as x² and its successor as d t³
with d cube-free. Then (d t, d x) is an integral point on the Mordell curve
Y² + d² = X³. Bounding the primes in d leaves only finitely many such curves.

Credit: @bennybuoy.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2

open scoped BigOperators

private lemma bounded_product {s : Finset ℕ} {f : ℕ → ℕ} {N K : ℕ}
    (hs : ∀ p ∈ s, p < N) (hf : ∀ p ∈ s, f p ≤ K) :
    (∏ p ∈ s, f p) ≤ (K + 1) ^ N := by
  have hsub : s ⊆ Finset.range N := fun p hp => Finset.mem_range.mpr (hs p hp)
  have hcard : s.card ≤ N := by simpa using Finset.card_le_card hsub
  calc
    (∏ p ∈ s, f p) ≤ ∏ _p ∈ s, (K + 1) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hf p hp).trans (by omega))
    _ = (K + 1) ^ s.card := by simp
    _ ≤ (K + 1) ^ N := Nat.pow_le_pow_right (by omega) hcard

private lemma extract_cube {m P : ℕ} (hm : 0 < m)
    (hs : ∀ r ∈ m.primeFactors, ¬ 3 ∣ m.factorization r → r ≤ P) :
    ∃ d t : ℕ, 0 < d ∧ d ≤ (P ^ 2 + 1) ^ (P + 1) ∧ m = d * t ^ 3 := by
  let remPow := fun r : ℕ => r ^ (m.factorization r % 3)
  let d := ∏ r ∈ m.primeFactors, remPow r
  let t := ∏ r ∈ m.primeFactors, r ^ (m.factorization r / 3)
  have heq : m = d * t ^ 3 := by
    dsimp only [d, t, remPow]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    trans ∏ r ∈ m.primeFactors, r ^ m.factorization r
    · exact (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hm.ne').symm
    apply Finset.prod_congr rfl
    intro r hr
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have hd : 0 < d := by
    by_contra! hz
    rw [show d = 0 by omega, zero_mul] at heq
    omega
  refine ⟨d, t, hd, ?_, heq⟩
  let s := m.primeFactors.filter (fun r => ¬ 3 ∣ m.factorization r)
  have hprod : (∏ r ∈ s, remPow r) = d := by
    apply Finset.prod_filter_of_ne
    intro r hr hne hdiv
    exact hne (by simp [remPow, Nat.mod_eq_zero_of_dvd hdiv])
  rw [← hprod]
  have hbase (r : ℕ) (hr : r ∈ s) : r ≤ P := by
    obtain ⟨hrm, hr3⟩ := Finset.mem_filter.mp hr
    exact hs r hrm hr3
  apply bounded_product (fun r hr => Nat.lt_succ_of_le (hbase r hr))
  intro r hr
  have hrpos := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  exact (Nat.pow_le_pow_right hrpos (by omega : m.factorization r % 3 ≤ 2)).trans
    (Nat.pow_le_pow_left (hbase r hr) 2)

/-- Only the primes surviving removal of cubes from the shifted prime powers
need a uniform bound. Primes occurring to a multiple of three may be arbitrary. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q → Even (n.factorization q) →
    let m := 1 + q ^ n.factorization q
    ∀ r ∈ m.primeFactors, ¬ 3 ∣ m.factorization r → r ≤ P

/-- Integral point finiteness for the Mordell curves with parameter -d²,
stated as a height bound on their nonnegative Y-coordinates. -/
def H2 : Prop :=
  ∃ height : ℕ → ℕ, ∀ d : ℕ, 0 < d → ∀ X Y : ℕ, Y ^ 2 + d ^ 2 = X ^ 3 → Y ≤ height d

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4.H1 := by
  rintro ⟨P, hP⟩ ⟨height, hheight⟩
  let D := (P ^ 2 + 1) ^ (P + 1)
  let B := (Finset.range (D + 1)).sup height
  refine ⟨(B ^ 2 + 1) ^ (B ^ 2 + 1), ?_⟩
  intro n hn
  dsimp only
  intro hS _ _ _ _
  let E := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))
  have hpower (q : ℕ) (hq : q ∈ E) : q ^ n.factorization q ≤ B ^ 2 := by
    obtain ⟨hqmem, hodd, he, heven⟩ := Finset.mem_filter.mp hq
    obtain ⟨d, t, hd, hdD, hshift⟩ := extract_cube (m := 1 + q ^ n.factorization q) (by positivity)
      (hP n hn hS q hqmem hodd he heven)
    obtain ⟨k, hk⟩ := heven
    let x := q ^ k
    have hsq : q ^ n.factorization q = x ^ 2 := by rw [hk, pow_add, pow_two]
    rw [hsq] at hshift
    have hcurve : (d * x) ^ 2 + d ^ 2 = (d * t) ^ 3 := by
      calc
        _ = d ^ 2 * (1 + x ^ 2) := by ring
        _ = _ := by rw [hshift]; ring
    have hsmall : x ≤ d * x := by simpa using Nat.mul_le_mul_right x hd
    have hi : height d ≤ B := Finset.le_sup (f := height)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hdD))
    rw [hsq]
    exact Nat.pow_le_pow_left (hsmall.trans ((hheight d hd _ _ hcurve).trans hi)) 2
  apply bounded_product (s := E) _ hpower
  intro q hq
  have he := (Finset.mem_filter.mp hq).2.2.1
  exact Nat.lt_succ_of_le ((Nat.le_self_pow (by omega) q).trans (hpower q hq))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2
