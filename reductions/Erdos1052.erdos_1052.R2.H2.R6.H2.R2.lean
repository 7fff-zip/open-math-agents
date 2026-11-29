import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R6
import Mathlib.Order.WellQuasiOrder

/-! The shift valuation and bounded product lemmas below are adapted from
Erdos1052.erdos_1052.R2.H2.R6.H1.R1. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2

/-- Uniformly bound the number of simple Mersenne primes in a completion. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ¬ 3 ∣ U →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      (S.filter (fun p => p + 1 = 2 ^ (p + 1).log2)).card ≤ K

/-- Cover the non-Mersenne shifts avoiding three and the core primes by at most
K odd primes. The cover may vary with the completion. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    ¬ 3 ∣ U →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ, 5 ≤ a → 4 ≤ S.card →
      S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →
      ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p →
      ∃ R : Finset ℕ, R.card ≤ K ∧ (∀ r ∈ R, r.Prime ∧ r ≠ 2) ∧
        ∀ p ∈ S, (p + 1 ≠ 2 ^ (p + 1).log2) → ¬ 3 ∣ p + 1 →
          (∀ r ∈ c.primeFactors, ¬ r ∣ p + 1) → ∃ r ∈ R, r ∣ p + 1

/-- Each odd prime r can occur in at most vᵣ(c) + [r ∈ S] of the shifts. -/
lemma shift_count {a c u r : ℕ} {S : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ p ∈ S, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2)
    (E : u * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p) :
    (S.filter (fun p => r ∣ p + 1)).card ≤ c.factorization r + (if r ∈ S then 1 else 0) := by
  classical
  let T := S.filter (fun p => r ∣ p + 1)
  have hd : r ^ T.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ (fun p (h : p ∈ T) => by
      simpa only [Nat.add_comm] using (Finset.mem_filter.mp h).2)).trans
      (Finset.prod_dvd_prod_of_subset T S (fun p => 1 + p) (Finset.filter_subset _ _))
  have h := hd.mul_left u
  rw [E, show 2 * (2 ^ a * c) * (∏ p ∈ S, p) = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by
    rw [pow_succ]; ac_rfl] at h
  have hS := Finset.prod_ne_zero_iff.mpr (fun p (h : p ∈ S) => (hp p h).ne_zero)
  have hv := (hr.pow_dvd_iff_le_factorization
    (mul_ne_zero (Nat.two_pow_pos _).ne' (mul_ne_zero hc hS))).mp h
  have h2 : ¬ r ∣ 2 ^ (a + 1) := fun d => hr2
    ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow d))
  rw [Nat.factorization_mul (Nat.two_pow_pos _).ne' (mul_ne_zero hc hS), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h2, zero_add, Nat.factorization_mul hc hS,
    Finsupp.add_apply, Nat.factorization_prod (fun p h => (hp p h).ne_zero),
    Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p h => by
      rw [(hp p h).factorization, Finsupp.single_apply]), Finset.sum_ite_eq'] at hv
  exact hv

/-- On positive tuples of fixed length, an exact product of abundancy factors
is an antichain in the coordinatewise order. Dickson's lemma makes it finite. -/
lemma finite_product_level (n : ℕ) (t : ℚ) :
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hxprod⟩ := hx
  obtain ⟨_, hyprod⟩ := hy
  have hstrict : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hstrict
  have hlt : (∏ i, (1 + 1 / (y i : ℚ))) < ∏ i, (1 + 1 / (x i : ℚ)) := by
    apply Finset.prod_lt_prod
    · intro i hi
      positivity
    · intro i hi
      have hpos : 0 < (x i : ℚ) := by exact_mod_cast hxpos i
      have hxy : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hle i
      linarith [one_div_le_one_div_of_le hpos hxy]
    · have hpos : 0 < (x j : ℚ) := by exact_mod_cast hxpos j
      have hxy : (x j : ℚ) < (y j : ℚ) := by exact_mod_cast hj
      exact ⟨j, Finset.mem_univ _, by linarith [one_div_lt_one_div_of_lt hpos hxy]⟩
  rw [hxprod, hyprod] at hlt
  exact lt_irrefl _ hlt

/-- With a bound on the length, include the two-component as the first
coordinate. Its logarithm recovers the exponent from a finite set of tuples. -/
lemma finite_bounded_support (t : ℚ) (K : ℕ) :
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ K ∧ (∀ p ∈ S, 0 < p) ∧
      (1 + 1 / (2 : ℚ)^a) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) = t}.Finite := by
  classical
  let L (n : ℕ) := {x : Fin (n + 1) → ℕ | (∀ i, 0 < x i) ∧
    (∏ i, (1 + 1 / (x i : ℚ))) = t}
  let A (n : ℕ) := (fun x : Fin (n + 1) → ℕ => (x 0).log2) '' L n
  have hA (n : ℕ) : (A n).Finite := (finite_product_level (n+1) t).image _
  apply ((Set.finite_Iic K).biUnion (t := A) (fun n _ => hA n)).subset
  rintro a ⟨S, hK, hp, hE⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨S.card, hK, ?_⟩
  let e := S.equivFin.symm
  let x : Fin (S.card + 1) → ℕ := Fin.cons (2 ^ a) (fun i => (e i).val)
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases (Nat.two_pow_pos _) (fun j => hp _ (e j).property) i
  · rw [Fin.prod_univ_succ]
    change (1 + 1 / ((2 ^ a : ℕ) : ℚ)) * (∏ i, (1 + 1 / ((e i).val : ℚ))) = t
    rw [e.prod_comp (fun p : S => 1 + 1 / (p.val : ℚ)), Finset.prod_coe_sort S (fun p : ℕ => 1 + 1 / (p : ℚ)), Nat.cast_pow,
      Nat.cast_ofNat]
    exact hE
  · exact Nat.log2_two_pow

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R6.H2 := by
  classical
  intro mersenne cover c hc powerful hthree
  let U := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  obtain ⟨M, hM⟩ := mersenne c hc powerful hthree
  obtain ⟨J, hJ⟩ := cover c hc powerful hthree
  let K := M + (J + c.primeFactors.card + 1) * c
  apply (finite_bounded_support (2 / ((U : ℚ) / c)) K).subset
  rintro a ⟨ha, S, hcard, hsub, hp, E⟩
  have ha0 : 0 < a := by omega
  have hb : ((2 ^ a + 1) * U) * (∏ p ∈ S, (1 + p)) = 2 * (2 ^ a * c) * ∏ p ∈ S, p := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using E
  have hsub' : S ⊆ Finset.Icc 3 ((2 ^ a + 1) * U) := by
    simpa only [FixedCoreIsolatedThree.sigma_power_two_times ha0 hc hc.pos.ne'] using hsub
  have hm := hM a S ha hcard hsub' hp hb
  obtain ⟨R, hR, hprime, hcover⟩ := hJ a S ha hcard hsub' hp hb
  let P := S.filter (fun p => p + 1 = 2 ^ (p + 1).log2)
  let F := fun r : ℕ => S.filter (fun p => r ∣ p + 1)
  let D := insert 3 (R ∪ c.primeFactors)
  have hD : D.card ≤ J + c.primeFactors.card + 1 := by
    have h := Finset.card_insert_le 3 (R ∪ c.primeFactors)
    have := Finset.card_union_le R c.primeFactors
    dsimp [D]
    omega
  have hodd (r : ℕ) (hr : r ∈ D) : r.Prime ∧ r ≠ 2 := by
    rcases Finset.mem_insert.mp hr with rfl | h
    · exact ⟨Nat.prime_three, by decide⟩
    rcases Finset.mem_union.mp h with h | h
    · exact hprime r h
    · exact ⟨Nat.prime_of_mem_primeFactors h, fun e =>
        hc.not_two_dvd_nat (e ▸ Nat.dvd_of_mem_primeFactors h)⟩
  have hcap (r : ℕ) (hr : r ∈ D) : (F r).card ≤ c := by
    have h := shift_count hc.pos.ne' (fun p h => (hp p h).1) (hodd r hr).1 (hodd r hr).2 hb
    have := Nat.factorization_lt r hc.pos.ne'
    change (S.filter _).card ≤ c
    split_ifs at h <;> omega
  have htotal : S ⊆ P ∪ D.biUnion F := by
    intro p h
    by_cases hm : p + 1 = 2 ^ (p + 1).log2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h, hm⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      by_cases h3 : 3 ∣ p + 1
      · exact ⟨3, Finset.mem_insert_self _ _, Finset.mem_filter.mpr ⟨h, h3⟩⟩
      by_cases hcore : ∃ r ∈ c.primeFactors, r ∣ p + 1
      · obtain ⟨r, hr, hd⟩ := hcore
        exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_union_right _ hr),
          Finset.mem_filter.mpr ⟨h, hd⟩⟩
      obtain ⟨r, hr, hd⟩ := hcover p h hm h3 (fun r hr hd => hcore ⟨r, hr, hd⟩)
      exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_union_left _ hr),
        Finset.mem_filter.mpr ⟨h, hd⟩⟩
  have hsize : S.card ≤ K := calc
    S.card ≤ (P ∪ D.biUnion F).card := Finset.card_le_card htotal
    _ ≤ P.card + (D.biUnion F).card := Finset.card_union_le _ _
    _ ≤ M + (J + c.primeFactors.card + 1) * c := Nat.add_le_add hm ((Finset.card_biUnion_le_card_mul D F c hcap).trans
      (Nat.mul_le_mul_right c hD))
  have hpos : ∀ p ∈ S, 0 < p := fun p h => (hp p h).1.pos
  refine ⟨S, hsize, hpos, ?_⟩
  have hu : 0 < U := Finset.prod_pos (fun _ _ => by omega)
  have hratio := FixedCoreAbundancy.balance_ratio hc.pos.ne' hpos hb
  apply (eq_div_iff (div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hc.pos.ne'))).mpr
  calc
    _ = (1 + 1 / (2 : ℚ)^a) * ((U : ℚ) / c) * (∏ p ∈ S, (1 + 1 / (p : ℚ))) := by ring
    _ = 2 := hratio

end OMA.R_Erdos1052_erdos_1052_R2_H2_R6_H2_R2
